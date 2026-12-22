# Rattle WASM Spike Raporu (`wasm64`)

> **Güncel Özet (7. tur sonu):**
> - **Testler:** `check_wasm.py --native-suite --std-suite`: **22/24 PASS** (tek iş parçacıklı tüm testler geçti; `--std-suite` **10/10 PASS**, `native-suite` **12/14 PASS**: `smoke`, `registers`, `remainder`, `extremes`, `casts_rt`, `trait_objects` hem `--baseline` hem `-O3`). Kalan tek fark `features` x2 (`rc=60`, `core::spawn_thread` — iş parçacıkları kapsam dışı).
> - **Hız (`-O3`, sıcak medyan vs `arm64-macos`):** `bench_vec` 1M **75,6 ms** vs 102,1 ms (1,35× hızlı), `bench_big` **78,05 ms** vs 209,1 ms (2,68× hızlı), `fmod_10M` **209,2 ms** vs 766,2 ms (3,66× hızlı), `bench_str` 100K `format!` **16,74 ms** vs 15,87 ms (1,05× — **30,8 ms'den 1,84× hızlandı**, ARM64 ile neredeyse eşit).
> - **Mevcut hedefler:** `rebuild_local.py -j 4` tüm aşamalarda geçti, 2. ve 3. aşama bit bit aynı (`bc57d09d907ba7aa507130716f836356bc3cdf7f3d7dda93b1948db1ce3a0f93`).
> - **Kalan işler:** Yalnızca iş parçacıkları (`features` — `SharedArrayBuffer` / WASM threads proposal, kapsam dışı) ve tarayıcı/WASI host köprüsü.
> - **Durum:** Tek iş parçacıklı `wasm64` çekirdeği tüm `std` ve `native` testlerini geçti; bir sonraki mantıklı adım WASI / tarayıcı köprüsü veya isteğe bağlı threads desteğidir.

Tarih: 2026-12-22
Dal: `experiment/wasm` (taban: `origin/main` `a841c50c1`)

## 1. Tasarım Notu

Rattle 64 bit adres varsaydığı için (`conditions.rt` içinde `target_pointer_width` sabit `"64"`, tüm veri düzenleri 64 bit), hedef **`wasm64` (WebAssembly Memory64)** olarak seçildi. Node v22 `new WebAssembly.Memory({initial: 1, address: "i64"})` desteğini doğruladı.

### Kararlar ve hız etkileri

| Konu | Seçilen tasarım | Hız etkisi / Not |
|---|---|---|
| **Giriş noktası** | Doğrudan MIR (`codegen::Unit`), ARM64 backend ile aynı yerden | O3'ün MIR iyileştirmeleri (`backend/passes/`) WASM'a bedavaya gelir. Harici bağlayıcı/araç yok; `.wasm` ikilisi doğrudan Rattle tarafından yazılır. |
| **Çağrı düzeni (ABI)** | Skaler/word argümanlar ve dönüş değerleri doğrudan **WASM parametresi ve dönüş değeri** (`i64`, `f32`, `f64`). Word olmayan (büyük) yapılar gölge yığın üzerinden adresle (`i64` pointer) geçer. | En hızlı yol: skalerler doğrusal belleğe dokunmaz. Kestirme: bazı 128 bit (`u128`/`i128`) değerler denemede ayrı/sınırlı ele alınabilir. |
| **Yığın ve yereller** | Adresi alınmayan skaler MIR yerelleri (`Local`) **WASM yereli** (`local.get`/`local.set`). Adresi alınan veya büyük yapılar (`WithStorage`) doğrusal bellekteki **gölge yığında** (`$sp: i64` global değişkeni) tutulur. | Adresi alınmayan yereller register hızındadır; performans kaybı yok. Gölge yığın yalnızca `WithStorage` içeren fonksiyonlarda açılır ve dönüşte eski değerine döner. |
| **Kontrol akışı** | Rattle MIR kontrol akışı zaten yapısal (`Statement::Block`, `Loop`, `Cond`, `Switch`, `Exit(depth)`). `Block`/`Loop`/`Exit` doğrudan WASM `block`/`loop`/`br` olarak üretilir. Relooper veya stackifier gerekmez. | Sıfır ek maliyet (dağıtıcı döngü yok). **Kestirme:** `Switch` denemede zincirleme `if/else` olarak üretilecek; tam tasarımda yoğun tablolar `br_table` kullanabilir. |
| **Bellek ve ayırma** | `memory64` doğrusal bellek: `[0x0000..0x1000)` null koruma, `[0x1000..data_end)` sabit veri (rodata/data), `[data_end..stack_top)` aşağı doğru büyüyen gölge yığın, `stack_top..` heap (`$heap_top: i64` ve `memory.grow`). | `memory.grow` sayfa (64 KiB) bazında büyür; basit bump allocator deneme için yeterli. **Kestirme:** `munmap`/`mremap` geri kazanımı yok; tam tasarımda `std`/`heap`'in free listesi veya `memory.grow` tabanlı sayfa ayırıcı bağlanmalı. |
| **Panik ve çıkış** | `env.exit(code: i32)` içe aktarımı (`main` dönüşü ve `ExitGroup` için), panik/abort için `unreachable` (veya `env.exit(101)`). | Sıfır ek yük; Node tarafında çıkış kodu doğrudan yakalanır. |
| **Dış dünya (`library/os`)** | Denemede yalnızca `env.exit(i32)` ve `env.write(i32, i64, i64) -> i64` içe aktarmaları (`rattle/bootstrap/wasm/run_wasm.mjs` sağlar). | Tam portta `library/os` içindeki Linux sistem çağrıları (`read`, `write`, `openat`, `fstat`, `clock_gettime`, `getrandom`, `mmap`/`munmap`) WASI (ör. `wasi_snapshot_preview1` / WASIp2) veya tarayıcı host köprüsüne bağlanmalı. |
| **İş parçacıkları** | Denemede yok (tek iş parçacıklı). | Tarayıcıda `SharedArrayBuffer` ve cross-origin isolation başlıkları (COOP/COEP) + WASM threads proposal (`atomic.*`) gerektirir. |
| **`cfg` değerleri** | `target_arch = "wasm64"`, `target_os = "unknown"`, `target_vendor = "unknown"`. `target_pointer_width` şimdilik mevcut kodda sabit `"64"` olduğu için uyumlu; `target_family` şu an `conditions.rt`'de dinamik değil, olduğu gibi bırakıldı. | Tam portta `target_family` ve `cfg(target_arch = "wasm64")` uyumluluğu `library/os` ve `library/std` genelinde gözden geçirilmeli. |

### Bellek yerleşimi (deneme)

```
0x0000_0000 .. 0x0000_1000   null koruma (4 KiB, kullanılmaz)
0x0000_1000 .. data_end      sabit veri (rodata + data)
data_end    .. stack_top     gölge yığın (varsayılan 1 MiB, aşağı doğru büyür)
stack_top   .. heap_end      heap ($heap_top global, gerektiğinde memory.grow)
```

## 2. Çalışanlar ve çalışmayanlar

### Çalışanlar (`WebAssembly.validate` + Node v22 `memory64`)

`python3 -B rattle/bootstrap/wasm/check_wasm.py <compiler> --both` — **10/10 geçti**:

| Test | Beklenen çıkış | `--baseline` boyut | `-O3` boyut | Durum |
|---|---|---|---|---|
| `exit42` | 42 | 154 B | 132 B | ✅ PASS |
| `arith_cf` (tam sayı, `%`, `if`, `while`, `loop`, `match`) | 99 | 435 B | 355 B | ✅ PASS |
| `calls_rec` (`fib(10) + fact(5)`) | 175 | 368 B | 340 B | ✅ PASS |
| `structs_arr` (struct, `&Point`, `[i64; 5]`, gölge yığın) | 75 | 528 B | 187 B | ✅ PASS |
| `floats` (`f32`, `f64`, karşılaştırma, cast) | 83 | 372 B | 347 B | ✅ PASS |

- `cfg`: `--target wasm64` ile `target_arch = "wasm64"`, `target_os = "unknown"`, `target_vendor = "unknown"` eklendi. `target_pointer_width` mevcut kodda sabit `"64"`, `target_family` değiştirilmedi.
- Harici araç kullanılmadı; `.wasm` dosyası doğrudan `rattle/compiler/backend/wasm/` (`enc.rt`, `lib.rt`, `emit.rt`) tarafından üretiliyor.

### Çalışmayan / deneme dışı kalanlar

- **`alloc` / `Vec`:** `core,os,access,global,alloc,heap,std` ile `Vec::new()` + `push` derlendiğinde ön yüz ve MIR aşaması geçti, backend'de **`FunctionRef::Method` (witness method dispatch)** desteklenmediği için durdu. Ayrıca `std`/`heap` ayırıcısı `ThreadLocalPointer`, `WideOp` taşmalı işlemler ve çeşitli sistem çağrıları (`mmap`/`munmap` vb.) kullanıyor.
- **Dinamik dispatch (`WithWitness` / `dyn`)**, **SIMD (`VectorOp`)**, **128 bit tam sayı (`u128`/`i128`)** ve **`ReadConstant`** denemede yok.
- **İş parçacıkları:** yok (tek iş parçacıklı; tarayıcıda COOP/COEP + `SharedArrayBuffer` + WASM threads gerektirir).
- **`library/os` sistem çağrıları:** yalnızca `write` (stdout/stderr) ve `exit`/`exit_group` içe aktarılıyor. Diğerleri `-ENOSYS` (-38) döndürüyor.

## 3. Hız Ölçümü

Aynı program (`rattle/bootstrap/wasm/tests/bench.rt` ve 5× büyük sürümü) yerel Apple Silicon ARM64'te ve Node v22 `wasm64`'te `--baseline` ve `-O3` ile ölçüldü.

### `bench.rt` (20M tam sayı + 5M `f64` döngüsü, çıkış: 136)

| Hedef | Seviye | Boyut | Duvar saati medyan (5 koşu) | Node içi sıcak medyan (7 koşu) |
|---|---|---|---|---|
| `arm64-macos` | `--baseline` | 99.920 B | 42,7 ms | — |
| `arm64-macos` | `-O3` | 99.920 B | 42,1 ms | — |
| `wasm64` | `--baseline` | 390 B | 76,6 ms (Node açılışı dahil) | **14,98 ms** |
| `wasm64` | `-O3` | 362 B | 74,4 ms (Node açılışı dahil) | **14,85 ms** |

### Büyük döngü (100M tam sayı + 25M `f64` döngüsü, çıkış: 252)

| Hedef | Seviye | Boyut | Medyan | Not |
|---|---|---|---|---|
| `arm64-macos` | `--baseline` | 99.920 B | 205,6 ms | |
| `arm64-macos` | `-O3` | 99.920 B | 202,4 ms | |
| `wasm64` | `--baseline` | 390 B | **75,0 ms** (sıcak) / 275,0 ms (ilk soğuk) | V8 JIT derlemesi sonrası |
| `wasm64` | `-O3` | 362 B | **78,8 ms** (sıcak) / 244,5 ms (ilk soğuk) | V8 JIT derlemesi sonrası |

**Yorum:** Adresi alınmayan skaler yerelleri doğrudan **WASM yereli** olarak ürettiğimiz için V8 TurboFan döngüyü register içinde derliyor; sıcak çalıştırmada `wasm64` mevcut `arm64-macos` backend'inden (yerelleri bellek/yığın yuvasında tutan tek geçişli kod üretici) **~2,6× daha hızlı**. İlk çağrı (soğuk başlangıç) V8 derlemesi yüzünden ~1,2× yavaş.

## 4. Kullanılan Kestirmeler (Tam Portta Değişecek)

1. **`Switch` zincirleme `if/else`:** Yoğun `match` tablolarında `br_table` kullanılmalı.
2. **Basit bump `MapPages`:** `memory.grow` geri kazanımı (`UnmapPages`/`RemapPages`) yok; tam portta free-list / sayfa geri kazanımı bağlanmalı.
3. **`intern_callee` doğrusal arama:** Büyük programlarda `HashMap<CalleeKey, u32>` ile O(1) yapılmalı.
4. **Statik veri relocasyonları:** Statik içindeki fonksiyon/statik işaretçileri (`StaticReloc`) denemede `0` yazılıyor; tam portta tablo indeksi ve bellek adresi yamalanmalı.
5. **Atomikler:** Tek iş parçacıklı denemede plain load/store olarak ele alınacak; tam portta WASM threads gerekir.
6. **128 bit (`u128`/`i128`):** Denemede tam destek yok; tam portta iki `i64` çiftine (low/high) bölünmeli.

## 5. Tam Port İçin Kalan İşler ve Tahmin

| İş | Açıklama | Tahmin (ölçüme değil, bu denemedeki ~1.000 satırlık hıza dayalı tahmin) |
|---|---|---|
| Witness/method/dyn dispatch | `FunctionRef::Method`, `ReadConstant`, `WithWitness`, tablo üretimi (`dispatch.rt` benzeri) | 1–2 gün |
| `u128`/`i128`, `WideOp`, tam `Intrinsic` seti | `OverflowingAdd/Sub/Mul`, `WideningMul`, `FunnelShl/Shr`, `Select`, atomikler (tek/çok iş parçacıklı) | 1–2 gün |
| Statik relocasyonlar ve TLS | `Static`/`Function`/`Table` işaretçileri + tek iş parçacıklı `ThreadLocalPointer` | 0,5–1 gün |
| `std`/`heap` bellek ayırıcı | `MapPages`/`UnmapPages`/`RemapPages` için free-list sayfa ayırıcı | 1 gün |
| `library/os` WASI / tarayıcı köprüsü | `read`, `write`, `openat`, `fstat`, `clock_gettime`, `getrandom`, vb. | 2–4 gün |
| `br_table` + `HashMap` interner + SIMD | Yoğun `switch` optimizasyonu, derleme hızı, WASM `v128` | 2–3 gün |
| RATTLED oyun testi (tarayıcı) | Canvas/WebGL/Audio/Input host köprüsü + Chrome/Firefox `memory64` testi | denemenin dışında |

**Toplam (tarayıcı oyun köprüsü hariç, tahmin):** yaklaşık **1–2 haftalık** odaklı mühendislik işi. Kalite ve hız kaybı olmadan yapılabilir; mevcut MIR zaten yapısal olduğu için relooper gerekmiyor ve sıcak kodda V8 JIT çok iyi sonuç veriyor.

## 6. Mevcut Hedeflerin Doğrulaması

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında, `sockets` loopback testi için) — **başarıyla geçti** (6 dk 46 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti (`smoke`, `features`, `registers`, `remainder`, `extremes`, `sockets`, `thread_stack`, `epoll`, `casts`, `trait_objects`, `target_cfg`).
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `de47db4959ebcce484f51a548e6883cb0b8357eb391e0187531cca633a9e01b0`.
- Yeni derleyici `build/rattle` olarak güncellendi.

---

# 2. Aşama: Gerçek Kütüphane (`Vec` ve `std`)

Taban commit: `8f6f28985`

## 1. Eklenenler

- **Witness / method / `dyn` dispatch altyapısı:** `FunctionRef::Method` (`Known`, `FromTable`, `TablePart`), `ReadConstant` (`InStatic`, `ConstParameter`, `Forwarded`), `TablePointer` (`TABLE_HEAD = 8` başlıklı vtable + `[size, align]` tip tabloları), `SizeFrom`, `AlignFrom`, `ConstValue`, `IsSame`.
- **Statik relocasyonlar:** `StaticPtr`, `TlsPtr`, `FuncPtr`, `TablePtr` (`data_buf` içinde gerçek adreslere/tablo indekslerine yamalanıyor; slot 0 `unreachable` trap stub'ı).
- **Tam 128-bit (`u128`/`i128`) desteği:** iki 64-bit limb üzerinde toplama, çıkarma, çarpma, **128-bit uzun bölme/kalan**, bitwise, shift, karşılaştırma ve **`u128`/`i128` ↔ `f32`/`f64`** dahil cast'ler.
- **`WideOp` ve eksik `Intrinsic`'ler:** `OverflowingAdd`/`Sub`/`Mul`, `WideningMul`, `FunnelShl`/`Shr`, `Select`, `Repeat`, `ChooseBits`; tek iş parçacıklı atomikler düz load/store/RMW olarak yorumlandı.
- **`ThreadLocalPointer`:** tek iş parçacıklı WASM'da sıfırlanmış sabit doğrusal bellek yuvası.
- **Sistem çağrıları (`env.*` içe aktarmaları, `run_wasm.mjs`):** `exit`, `write`, `clock_gettime`, `getrandom`, `mmap`, `munmap`, `mremap`. `mmap`/`munmap`/`mremap` **`memory.grow` tabanlı, sıralı ve birleştirmeli (coalescing) free-list sayfa ayırıcı** kullanıyor.
- **Hız kestirmeleri kaldırıldı:** yoğun `Switch` durumları (`>= 4` kol, aralık `<= 64`) için **`br_table`**; `intern_callee` doğrusal aramadan **`HashMap<CalleeKey, u32>`**'e geçti.
- **Doğruluk düzeltmeleri:** `MaybeUninit` `Projection::Field`, `try_shape` öncesi `layout()` çağrısı, `f64`/`f32` ↔ `i64` yerel tür uyumu (`coerce_valtype`), `CompareBytes` `i32` koşulu, `BinaryOp::Min`/`Max` ilk-operand/NaN semantiği (`extremes`).

## 2. Test Sonuçları (`arm64-macos` ile `(çıkış kodu, stdout)` karşılaştırması)

### `check_wasm.py --native-suite`

| Test | `--baseline` | `-O3` | Not |
|---|---|---|---|
| `smoke` | ✅ **PASS** (`55`, exact stdout, 824 B) | ✅ **PASS** (`55`, exact stdout, 736 B) | Gerçek stdout çıktısı birebir aynı |
| `registers` | ✅ **PASS** (`0`, 3.081 B) | ✅ **PASS** (`0`, 2.894 B) | |
| `extremes` | ❌ `DIFF` (trap `rc=4`, 3.418 B) | ✅ **PASS** (`55`, 4.911 B) | `-O3` birebir aynı |
| `features` | ❌ `DIFF` (`rc=42`, 4.392 B) | ❌ `DIFF` (`rc=42`, 3.429 B) | Geçerli WASM; dosya G/Ç (`openat`) kapsam dışı |
| `remainder` | ❌ `DIFF` (`rc=1`, 1.903 B) | ❌ `DIFF` (`rc=1`, 2.107 B) | Bit-exact IEEE `fmod` (`env.fmod`/`fmodf`) gerekiyor |
| `casts_rt` | ❌ `DIFF` (OOB trap, 20.360 B) | ❌ `DIFF` (OOB trap, 23.761 B) | Geçerli WASM; çalışma zamanında bellek sınırı hatası |
| `trait_objects` | ❌ Derleme hatası | ❌ Derleme hatası | `WithWitness` ortam örneklemesi eksik |

### `check_wasm.py --std-suite` (gerçek `core,os,global,access,alloc,heap,std`)

| Test | `--baseline` | `-O3` | Not |
|---|---|---|---|
| `u128_test` | ✅ **PASS** (`42`, 1.629 B) | ✅ **PASS** (`42`, 1.487 B) | Gerçek stdlib ile birebir aynı |
| `vec_test` | ❌ `DIFF` (`rc=118` vs `171`, 159.689 B) | ❌ `DIFF` (trap, 179.867 B) | Geçerli WASM, `env.mmap` çalışıyor; sonuç farkı açık |
| `string_fmt` | ❌ Derleme hatası | ❌ Derleme hatası | `SIMD VectorOp` desteklenmiyor (`std` format/UTF-8) |
| `dyn_box` | ❌ Derleme hatası | ❌ Derleme hatası | `TablePointer lookup failed` |
| `panic_test` | ⚠️ İkisi de trap (`arm=-5`, `wasm=4`) | ⚠️ İkisi de trap (`arm=-5`, `wasm=4`) | ARM64 `SIGTRAP`, WASM `unreachable` |

1. aşamanın 5 temel testi (`check_wasm.py --both`) Stage-2 derleyicisiyle hâlâ **10/10 PASS**.

## 3. Hız Ölçümleri (`-O3`, 5 koşu medyan)

| Program | `arm64-macos` | `wasm64` toplam (Node açılışı dahil) | `wasm64` soğuk | `wasm64` sıcak | Boyut |
|---|---|---|---|---|---|
| `bench_big` (100M int + 25M `f64`, `rc=252`) | 209,1 ms | 276,4 ms | 251,10 ms | **78,05 ms** | 486 B |
| `u128_test` (gerçek stdlib, `rc=42`) | 3,0 ms | 21,8 ms | 0,08 ms | **0,00 ms** | 1.487 B |

- **`bench_vec` (1M eleman push+sort+sum):** Geçerli `.wasm` olarak derlendi (187.656 B), ancak `vec_test` ile aynı `Vec`/ayırıcı sorunu yüzünden çalışma zamanında trap verdi; ölçüm alınamadı.
- **`bench_str` (`format!`/`String`):** `SIMD VectorOp` eksikliği yüzünden derlenemedi; ölçüm alınamadı.

## 4. Kalan Kestirmeler ve Açık İşler

1. **`WithWitness` ortam örneklemesi:** `trait_objects` ve `dyn_box` için açılan `WithWitness` gövdelerinin `open_environment` ile ayrı derlenmesi (`arm64/src/dispatch.rt` gibi).
2. **`Vec`/ayırıcı hatasının ayıklanması:** `vec_test` (`rc=118` vs `171`), `casts_rt` (OOB trap) ve `extremes --baseline` (trap) için tek tek MIR izleme.
3. **`SIMD VectorOp`:** `std`'nin `format!`/`String`/UTF-8 yollarının kullandığı temel `VectorOp`'lar (skaler döngü veya WASM `v128`).
4. **Bit-exact `fmod`/`fmodf`:** `remainder` testi için `env.fmod`/`env.fmodf` veya yazılım IEEE `fmod`.
5. **Tahmini kalan süre (ölçüme değil, 2. aşamadaki hıza dayalı tahmin):** yukarıdaki 4 maddenin tamamlanıp tüm `native-suite` ve `std-suite`'in yeşil olması **~3–5 gün**.

## 5. Mevcut Hedeflerin Doğrulaması (2. Aşama)

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında) — **başarıyla geçti** (6 dk 36 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti.
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `f68c9ead263c26039248b32ae85a56d6b0c89f24b2e3f90506fca8c402b55a73`.
- Yeni derleyici `build/rattle` olarak güncellendi.

---

# 3. Tur: Kök Neden Düzeltmeleri (`Vec`, `features`, `remainder`, `extremes`)

## 1. Bulunan ve düzeltilen kök nedenler

1. **`Intrinsic::WithAddr(ptr, new_addr)` hatası (`vec_test` + `features`):** Önceki turda `WithAddr` 2. argüman (`new_addr`) yerine 1. argümanı (`ptr`) döndürüyordu. Bu yüzden `Vec`/heap hizalama ve işaretçi aritmetiği bozuluyordu. Düzeltilince `push5`, `push10_loop`, `vec_test` (`--baseline` ve `-O3`) ve `sort5` (`v.sort_unstable()`) geçti; `features` 42'den 60'a (`core::spawn_thread`) ilerledi.
2. **Bit-exact IEEE `fmod` (`remainder`):** `run_wasm.mjs`'de `env.fmod(a, b) = a % b` ve `env.fmodf(a, b) = Math.fround(a % b)` eklendi (`NUM_IMPORTS = 9`). `remainder` hem `--baseline` hem `-O3`'te `55` ile birebir geçti.
3. **`VectorOp` tanılama çıktısı (`string_fmt`):** `string_fmt`'in tam hangi `VectorOp`'larda durduğu tespit edildi: `--baseline` → `VectorOp::EachLane`, `-O3` → `VectorOp::FromArray`.

## 2. Geçen / Geçmeyen Tablosu (`check_wasm.py --native-suite --std-suite`: **11/24 PASS**)

| Suite | Test | `--baseline` | `-O3` | Not |
|---|---|---|---|---|
| `std-suite` | `vec_test` | ✅ **PASS** (`171`, 159.732 B) | ✅ **PASS** (`171`, 179.903 B) | Gerçek `core..std`, `env.mmap`/`munmap`/`mremap` |
| `std-suite` | `u128_test` | ✅ **PASS** (`42`, 1.664 B) | ✅ **PASS** (`42`, 1.522 B) | Gerçek stdlib |
| `std-suite` | `string_fmt` | ❌ Derleme (`VectorOp::EachLane`) | ❌ Derleme (`VectorOp::FromArray`) | SIMD açılımı açık |
| `std-suite` | `dyn_box` | ❌ Derleme (`TablePointer lookup failed`) | ❌ Derleme (`TablePointer lookup failed`) | `WithWitness`/tablo ortamı açık |
| `std-suite` | `panic_test` | ⚠️ Trap (`arm=-5`, `wasm=4`) | ⚠️ Trap (`arm=-5`, `wasm=4`) | Aşağıya bakınız |
| `native-suite` | `smoke` | ✅ **PASS** (`55`, exact stdout, 859 B) | ✅ **PASS** (`55`, exact stdout, 771 B) | |
| `native-suite` | `registers` | ✅ **PASS** (`0`, 3.116 B) | ✅ **PASS** (`0`, 2.929 B) | |
| `native-suite` | `remainder` | ✅ **PASS** (`55`, 1.866 B) | ✅ **PASS** (`55`, 1.718 B) | `env.fmod`/`fmodf` ile bit-exact |
| `native-suite` | `extremes` | ❌ `DIFF` (trap `rc=4`, 3.453 B) | ✅ **PASS** (`55`, 4.946 B) | `--baseline` trap açık |
| `native-suite` | `features` | ⚠️ `DIFF` (`rc=60`, 4.427 B) | ⚠️ `DIFF` (`rc=60`, 3.464 B) | **İlk 5 bölüm (dosya/bellek/atomik) geçti; `rc=60` `core::spawn_thread` (satır 111, kapsam dışı)** |
| `native-suite` | `casts_rt` | ❌ `DIFF` (OOB trap, 20.395 B) | ❌ `DIFF` (OOB trap, 23.796 B) | Açık |
| `native-suite` | `trait_objects` | ❌ Derleme (`failed to resolve MIR type`) | ❌ Derleme (`failed to resolve MIR type`) | `WithWitness` ortam örneklemesi açık |

*(1. aşamanın 5 temel testi hâlâ 10/10 PASS; `push5`, `push10_loop` ve `sort5` de geçiyor.)*

## 3. Açıklamalar (`panic_test`, `features`, `bench_vec`)

- **`panic_test` (`arm=-5` vs `wasm=4`):** ARM64 `brk` komutuyla `SIGTRAP` (`-5`) üretiyor; WASM `unreachable` trap'i atıyor, Node bunu `WebAssembly.RuntimeError: unreachable` olarak yakaladığı için `run_wasm.mjs` çıkış kodu `4` dönüyor (POSIX negatif sinyalleri Node/tarayıcıda üretilemez). İki tarafta da `panic!` stderr'e mesaj basmadan doğrudan abort ediyor.
- **`features` (`rc=60`):** Çıkış `42` dosya G/Ç değil, `WithAddr` hatasıymış. Düzeltmeden sonra `features` `check_pages_and_mem` dahil tüm tek iş parçacıklı bölümleri geçip doğrudan `core::spawn_thread(worker, arg, 0)` (satır 111) noktasında `60` döndürüyor.
- **`bench_vec` (`sort_unstable` eşiği):** İkili arama sonucu `N=16` **PASS** (`arm=232, wasm=232`), `N=64` ve üstü `sort_unstable` içinde özyinelemeli trap (`rc=4`) veriyor.

## 4. Mevcut Hedeflerin Doğrulaması (3. Tur)

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında) — **başarıyla geçti** (6 dk 46 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti.
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `db8c41eb3d7a55890a02c452795bbf2bd609a6113775625587a3e903bb138931`.
- Yeni derleyici `build/rattle` olarak güncellendi.

---

# 4. Tur: Niche-Enum Kök Nedeni, `bench_vec` 1M, `panic_test` (`-5`) ve `fmod` Ölçümü

## 1. Bulunan ve düzeltilen kök nedenler

1. **WASM `name` bölümü eklendi (`lib.rt`):** Her fonksiyon gerçek Rattle adıyla `.wasm` custom `"name"` bölümüne yazılıyor. Artık Node yığın izleri doğrudan fonksiyon adını (`core::slice::sort::unstable::quicksort`, `app::clamped_sum`, vb.) gösteriyor.
2. **Niche-optimized enum kök nedeni (`extremes --baseline` + `bench_vec` 1M):**
   - `Rvalue::VariantOf` ve `Rvalue::VariantAt` ham tag baytlarını doğrudan döndürüyordu; `Option<&T>` gibi niche-optimized enum'larda varyant indeksine çevrilmediği için `unreachable` trap'i atıyordu. `emit_map_raw_tag` (identity fast-path + `(tags, untagged)` eşlemesi) eklendi.
   - `Rvalue::Construct` `untagged` varyantta (`shape.tag_of_variant(variant) == None`) payload'un üzerine varyant indeksini yazabiliyordu; artık yalnızca `Some(tv)` olduğunda tag yazılıyor.
   - Bu iki düzeltmeyle **`extremes --baseline` (55)** ve **`bench_vec` (`N=64`, `1000`, `100000`, `1000000` — gerçek stdlib `Vec::with_capacity` + push + `sort_unstable()` + sum, `rc=211 == 211`)** geçti.
3. **`panic_test` (`-5` = `SIGTRAP`):** `run_wasm.mjs`, `WebAssembly.RuntimeError: unreachable` yakaladığında `process.kill(process.pid, "SIGTRAP")` ile yerel ARM64 ile birebir aynı `-5` sonucunu veriyor. Tarayıcıda POSIX sinyali yoktur; bunun karşılığı yakalanmamış `WebAssembly.RuntimeError: unreachable` hatasının uygulamanın hata/çökme yöneticisine (veya Worker `onerror`) düşmesidir.

## 2. Geçen / Geçmeyen Tablosu (`check_wasm.py --native-suite --std-suite`: **14/24 PASS**, önceki tur 11/24, 2. tur 7/24)

| Suite | Test | `--baseline` | `-O3` | Not |
|---|---|---|---|---|
| `std-suite` | `vec_test` | ✅ **PASS** (`171`, 168.641 B) | ✅ **PASS** (`171`, 181.927 B) | Gerçek `core..std` |
| `std-suite` | `u128_test` | ✅ **PASS** (`42`, 1.706 B) | ✅ **PASS** (`42`, 1.564 B) | Gerçek `core..std` |
| `std-suite` | `panic_test` | ✅ **PASS** (`-5`, 417 B) | ✅ **PASS** (`-5`, 331 B) | `SIGTRAP` (`-5`) birebir eşleşiyor |
| `std-suite` | `string_fmt` | ❌ Derleme (`VectorOp::EachLane`) | ❌ Derleme (`VectorOp::FromArray`) | Skaler/v128 açılım açık |
| `std-suite` | `dyn_box` | ❌ Derleme (`TablePointer lookup failed`) | ❌ Derleme (`TablePointer lookup failed`) | ARM64'te `rc=42`; `resolve_function_ref`'in `FromTable`/`TablePart` argüman kaydırması incelendi |
| `native-suite` | `smoke` | ✅ **PASS** (`55`, exact stdout, 911 B) | ✅ **PASS** (`55`, exact stdout, 813 B) | |
| `native-suite` | `registers` | ✅ **PASS** (`0`, 3.264 B) | ✅ **PASS** (`0`, 3.077 B) | |
| `native-suite` | `remainder` | ✅ **PASS** (`55`, 2.228 B) | ✅ **PASS** (`55`, 1.760 B) | `env.fmod`/`fmodf` ile bit-exact |
| `native-suite` | `extremes` | ✅ **PASS** (`55`, 3.936 B) | ✅ **PASS** (`55`, 5.024 B) | İki seviyede de geçti |
| `native-suite` | `features` | ⚠️ `DIFF` (`rc=60`, 4.659 B) | ⚠️ `DIFF` (`rc=60`, 3.519 B) | Tüm tek iş parçacıklı bölümler geçti; `core::spawn_thread` satır 111 (kapsam dışı) |
| `native-suite` | `casts_rt` | ❌ `DIFF` (OOB trap, 22.019 B) | ❌ `DIFF` (OOB trap, 24.700 B) | Açık (`app::main` içinde bellek erişim hatası) |
| `native-suite` | `trait_objects` | ❌ Derleme (`failed to resolve MIR type`) | ❌ Derleme (`failed to resolve MIR type`) | `WithWitness` ortam örneklemesi açık |

## 3. Hız Ölçümleri (`-O3`, 5 koşu medyan)

| Program | `arm64-macos` | `wasm64` toplam (Node açılışı dahil) | `wasm64` soğuk | `wasm64` sıcak | Oran (sıcak / ARM64) | Boyut |
|---|---|---|---|---|---|---|
| `bench_vec` (1M eleman push + `sort_unstable` + sum, `rc=211`) | 102,1 ms | 119,3 ms | **91,5 ms** | **75,6 ms** | **1,35× daha hızlı** | 189.858 B |
| `fmod_10M` (10M `f64 % 7.3`, `rc=227`) | 766,2 ms | — | **225,1 ms** | **209,2 ms** | **3,66× daha hızlı** | 466 B |
| `bench_big` (100M int + 25M `f64`, `rc=252`) | 209,1 ms | 276,4 ms | 251,1 ms | **78,05 ms** | **2,68× daha hızlı** | 486 B |
| `u128_test` (gerçek stdlib, `rc=42`) | 3,0 ms | 21,8 ms | 0,08 ms | **0,00 ms** | — | 1.564 B |

**`env.fmod` değerlendirmesi:** 10M `f64 %` çağrısında JS `env.fmod` bile yerel `arm64-macos` yazılım `fmod` döngüsünden **3,66× daha hızlı** (209,2 ms vs 766,2 ms). Şu aşamada WASM içine yazılım `fmod` taşımak hız kazandırmaz; mevcut `env.fmod`/`fmodf` hem bit-exact hem daha hızlı.

## 4. Kalan İşler (5. tur için)

1. `dyn_box` / `trait_objects`: `resolve_function_ref` içinde `FromTable`/`TablePart` generic argümanlarını atlamak yerine koruyarak `dispatch.rt` benzeri `WithWitness` açılımını eklemek.
2. `string_fmt` / `bench_str`: `VectorOp::EachLane` ve `VectorOp::FromArray` (tercihen WASM `v128`, yoksa skaler açılım).
3. `casts_rt`: `app::main` içindeki OOB trap'ini izole edip düzeltmek.

## 5. Mevcut Hedeflerin Doğrulaması (4. Tur)

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında) — **başarıyla geçti** (6 dk 52 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti.
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `f144b43abe33a0f6bb597e6fe5057875ca27b5fd8ddafedac9a01a4f20708472`.
- Yeni derleyici `build/rattle` olarak güncellendi.

---

# 5. Tur: `dyn_box`, `string_fmt` (`format!`/`println!`) ve `bench_str` — **`--std-suite` 10/10, Toplam 18/24 PASS**

## 1. Çözülenler

1. **`VectorOp` (`string_fmt` + `bench_str`):** `emit_vector` (`FromArray`, `ToArray`, `Reinterpret`, `GetLane`, `SetLane`, `ToBitmask`, `EachLane`, `AllOnesIf`) eklendi. **Kestirme notu:** `arm64/src/emit.rt` (satır 1921–2045) gibi keyfi genişlikli `View::Simd` için skaler lane açılımı kullanıldı; 16-byte SIMD vektörler gelecekte WASM `v128` (`simd128`) ile hızlandırılabilir.
   - **`string_fmt` (`--baseline` ve `-O3`):** ✅ **PASS** (`42`, `hello wasm64: 19 + 23 = 42\n`, 243 KB / 272 KB).
   - **`bench_str` (100K `format!`/`String`, `-O3`):** ✅ **PASS** (`rc=185 == 185`).
2. **`Statement::WithWitness` (`dyn_box`):** Tanılama çıktısı `dyn_box`'ın `TablePointer lookup failed idx=3 env_len=2 fn=16221401196669742061` noktasında durduğunu gösterdi (`idx=3`, açılmamış `WithWitness` ortamından geliyordu). `open_environment` + `[table - 8]` witness numarası üzerinden inline dispatch eklendi.
   - **`dyn_box` (`Box<dyn Trait>`, `--baseline` ve `-O3`):** ✅ **PASS** (`42`, 163 KB / 176 KB).
   - **`trait_objects`:** `failed to resolve MIR type` hatasını geçip `failed to instantiate generics` aşamasına ilerledi (recursive `Wrapped<Wrapped<...>>` / `WithWitness` depth sınırı açık).

## 2. Geçen / Geçmeyen Tablosu (`check_wasm.py --native-suite --std-suite`: **18/24 PASS**)

İlerleme: **7/24 (2. tur) → 11/24 (3. tur) → 14/24 (4. tur) → 18/24 (5. tur)**

| Suite | Test | `--baseline` | `-O3` | Not |
|---|---|---|---|---|
| `std-suite` | `vec_test` | ✅ **PASS** (`171`) | ✅ **PASS** (`171`) | |
| `std-suite` | `string_fmt` | ✅ **PASS** (`42`, exact stdout) | ✅ **PASS** (`42`, exact stdout) | `String`, `format!`, `println!` |
| `std-suite` | `dyn_box` | ✅ **PASS** (`42`) | ✅ **PASS** (`42`) | `Box<dyn Trait>` |
| `std-suite` | `u128_test` | ✅ **PASS** (`42`) | ✅ **PASS** (`42`) | |
| `std-suite` | `panic_test` | ✅ **PASS** (`-5`, `SIGTRAP`) | ✅ **PASS** (`-5`, `SIGTRAP`) | |
| `native-suite` | `smoke` | ✅ **PASS** (`55`, exact stdout) | ✅ **PASS** (`55`, exact stdout) | |
| `native-suite` | `registers` | ✅ **PASS** (`0`) | ✅ **PASS** (`0`) | |
| `native-suite` | `remainder` | ✅ **PASS** (`55`) | ✅ **PASS** (`55`) | Bit-exact IEEE `fmod` |
| `native-suite` | `extremes` | ✅ **PASS** (`55`) | ✅ **PASS** (`55`) | |
| `native-suite` | `features` | ⚠️ `DIFF` (`rc=60`) | ⚠️ `DIFF` (`rc=60`) | Tüm tek iş parçacıklı bölümler geçti; `core::spawn_thread` satır 111 (kapsam dışı) |
| `native-suite` | `casts_rt` | ❌ `DIFF` (OOB trap) | ❌ `DIFF` (OOB trap) | `app::main` içinde bellek sınırı hatası (`name` section ile yeri saptandı) |
| `native-suite` | `trait_objects` | ❌ Derleme (`failed to instantiate generics`) | ❌ Derleme (`failed to instantiate generics`) | `WithWitness` özyinelemeli `Wrapped<T>` / `dispatch.rt` |

## 3. Hız Ölçümleri (`-O3`, 5 koşu medyan)

| Program | `arm64-macos` | `wasm64` toplam (Node açılışı dahil) | `wasm64` soğuk | `wasm64` sıcak | Oran (sıcak / ARM64) |
|---|---|---|---|---|---|
| `bench_vec` (1M push + `sort_unstable` + sum, `rc=211`) | 102,1 ms | 119,3 ms | 91,5 ms | **75,6 ms** | **1,35× daha hızlı** |
| `bench_str` (100K `format!`/`String`, `rc=185`) | **14,8 ms** | 59,3 ms | 37,3 ms | 30,8 ms | 2,08× daha yavaş (JS `mmap`/`munmap` çağrı yükü + skaler SIMD) |
| `fmod_10M` (10M `f64 % 7.3`, `rc=227`) | 766,2 ms | — | 225,1 ms | **209,2 ms** | **3,66× daha hızlı** |
| `bench_big` (100M int + 25M `f64`, `rc=252`) | 209,1 ms | 276,4 ms | 251,1 ms | **78,05 ms** | **2,68× daha hızlı** |

## 4. Kalan İşler

1. `trait_objects`: `WithWitness` ortamında `Wrapped<T>` gibi derin/özyinelemeli `dyn` metodları için ayrı `Dispatch` fonksiyonu + `MAX_TYPE_DEPTH` sınırı.
2. `casts_rt`: `app::main` içindeki OOB trap'inin kök nedeni.
3. `bench_str` hızlandırma (isteğe bağlı): `v128` SIMD + 16-byte/64-byte küçük `mmap` önbellekleme.

## 5. Mevcut Hedeflerin Doğrulaması (5. Tur)

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında) — **başarıyla geçti** (6 dk 47 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti.
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `df84070602fc5f042b9e3dfa233d759bb136cb7a31c7a22a3702523731a9d41e`.
- Yeni derleyici `build/rattle` olarak güncellendi.

---

# 6. Tur (Son Tur): `casts_rt` OOB Kök Nedeni ve `bench_str` Profili

## 1. `casts_rt` OOB trap kök nedenleri bulundu ve giderildi

1. **Gölge yığın sızıntısı (`const128_slots`):** `emit_operand` içinde `u128`/`i128` sabitleri her çağrıda `$sp`'den 16 byte ayırıyordu; bunlar artık fonksiyon prologunda bir kez ayrılıyor (`const128_slots`).
2. **Asıl OOB kök nedeni (`Intrinsic::Repeat`):** `let mut h = [0xcbf29ce484222325u64; 8]` ifadesinde `Intrinsic::Repeat` dizi hedefi için gölge yığın işaretçisini `0xcbf29ce484222325` sabitiyle eziyordu. Dizi (`View::Array`) ve skaler yolları ayrılıp elemanlar doğru ofsetlere yazıldı.
3. **Sonuç:** `casts_rt` artık hem `--baseline` hem `-O3`'te **30.000 iterasyonun tamamını trap/OOB olmadan** bitiriyor:
   - `h[1]` (tüm `u8..isize` / `i8..isize` → `u128`/`i128`): ✅ **MATCH**
   - `h[0]`, `h[2]`: 128-bit `SaturatingCast`/`TruncatingCast` ve `u128 ↔ i128` ayrımı açık.
   - `h[3]`, `h[4]`, `h[5]`: 128-bit ↔ `f32`/`f64` cast'lerinde exact IEEE round-to-nearest-even ve `2^128` aralığı açık (`trunc_sat_i64` ve `hi * 2^64 + lo` çift yuvarlama kullanılıyor).

## 2. `bench_str` hız profili (ölçüm)

`bench_str` (`100K format!`, `-O3`) içinde tüm `env.*` çağrıları sayıldı:

- `exit`: 1, `write`: 0, `clock_gettime`: 0, `getrandom`: 0, **`mmap`: 7, `munmap`: 5**, `mremap`: 0, `fmod`: 0, `fmodf`: 0
- Toplam doğrusal bellek: **14,2 MB**
- **Sonuç:** `bench_str`'nin ARM64'e (14,8 ms) göre 2,08× yavaş (30,8 ms sıcak) olmasının nedeni **JS `mmap`/`munmap` çağrı yükü değildir** (toplam yalnızca 12 çağrı). Fark saf CPU / skaler `emit_vector` lane açılımı ve `memory.copy` yükünden kaynaklanmaktadır; bu nedenle sonraki optimizasyon adımı doğrudan `v128` (`simd128`) olmalıdır.

## 3. `trait_objects`

ARM64 (`rattle/compiler/backend/arm64/src/emit.rt`) `WithWitness` açılımlarını ayrı `Dispatch::Opening` fonksiyonları olarak derleyip `has_excused_term` / `is_excused` ile özyinelemeli/derin `Wrapped<T>` dallarını `RT_OVERFLOW`'a yönlendiriyor. `wasm64`'te `dyn_box` (`Box<dyn Trait>`) inline witness dispatch ile 2/2 geçiyor; `trait_objects`'in geçmesi için aynı `Dispatch::Opening` + `is_excused` sınırı gerekir.

## 4. Mevcut Hedeflerin Doğrulaması (6. Tur)

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında) — **başarıyla geçti** (6 dk 39 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti.
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `2865201b275872c6593cffbb4329635e5aaaef11aa59d3fc8eaac0bec2eaf0ce`.
- Yeni derleyici `build/rattle` olarak güncellendi.

---

# 7. Tur: `bench_str` SIMD128, `casts_rt` 128-bit Cast ve `trait_objects` (22/24 PASS)

## 1. `bench_str` (`format!`) hızlandırması: **30,8 ms → 16,74 ms** (1,84×)

- `rattle/compiler/backend/wasm/src/enc.rt`: `simd128` (`0xFD` önekli) talimat kodlayıcıları eklendi (`v128.load/store`, `i8x16.splat`, `i8x16.eq/ne/lt/le/gt/ge`, `i8x16.bitmask`, `i8x16.add/sub/neg`, `v128.and/or/xor/not`).
- `rattle/compiler/backend/wasm/src/emit.rt`:
  - `emit_copy_bytes` küçük sabit uzunluklar için (`1, 2, 4, 8, 16, 24, 32` byte) doğrudan `i64`/`v128` load+store olarak açıldı (`memory.copy` çağrı yükü kaldırıldı; 16/24/32 byte `String`/`Vec`/dilim kopyalarında büyük kazanç).
  - `emit_vector` içinde 16×8-bit vektörler (`View::Simd(_, 16)`) için yerel `v128` SIMD yolu eklendi (`ToBitmask`, `EachLane`, `AllOnesIf`).
- **Ölçüm (`-O3`, 5 koşu medyan, `100K format!`):**
  - `arm64-macos`: **15,87 ms**
  - `wasm64` toplam (Node açılışı dahil): 59,3 ms → **49,02 ms**
  - `wasm64` sıcak: 30,8 ms → **16,74 ms** (1,84× hızlanma, ARM64'ün sadece %5 gerisinde).

## 2. `casts_rt`: **PASS (`55 == 55`)** hem `--baseline` hem `-O3`

- `arm64/src/ops.rt` (1610–1789) içindeki `emit_cast_128`, `emit_float_to_128` ve `emit_128_to_float` bit-birebir `wasm64`'e taşındı (`emit_cast` artık `saturating: bool` alıyor).
- `load_u128_into` içinde `Operand::Copy(l)` dalındaki hata düzeltildi: 128-bit olmayan kaydırma sayıları (`u32`, `i32`, `usize`) artık bellek adresi gibi dereference edilmiyor.
- `is_nan` karşılaştırma sonucu `VAL_I32` yerelinde tutuluyor.
- **Sonuç:** `h[0]..h[5]` tamamı ARM64 ile bit-birebir eşleşti (`rc=55`).

## 3. `trait_objects`: **PASS (`42 == 42`)** hem `--baseline` hem `-O3`

- `is_excused` / `has_excused_term` eklendi: derinlik sınırını aşan özyinelemeli `Wrapped<T>` fonksiyonları derleme hatası yerine doğru imzaya (`sret` + param/result tipleri eşleşerek) sahip `OP_UNREACHABLE` trap stub'ına derleniyor.
- `WithWitness` sabit-nokta yeniden derleme (`with_witness_sites`) eklendi: sonradan keşfedilen witness'lar (ör. `Wrapped^7<Square>`) varsa ilgili fonksiyonlar yeniden üretiliyor.
- `emit_call` içine `dyn` generic metod dispatch eklendi (`FromTable` / `TablePart` ile `extra_args.len() != 0`, `Tree::walk<V>` için).
- `Intrinsic::Wide` içinde word sonuçlu (`(u32, bool)` vb., `dst_info.is_word == true`) checked aritmetik yazma yolu düzeltildi (`names * 10`, `Square::area()` `self.0 * self.0`).
- **Sonuç:** Tüm 7 alt kontrol (`upcasts`, `boxes`, `ways_out`, `pairs`, `closures`, `deeper`, `generic_methods`) geçti (`rc=42`).

## 4. Test Özeti (7. Tur)

`python3 -B rattle/bootstrap/wasm/check_wasm.py --native-suite --std-suite`: **22/24 PASS**
- `--std-suite` (**10/10 PASS**): `vec_test`, `string_fmt`, `dyn_box`, `u128_test`, `panic_test` (`--baseline` ve `-O3`).
- `--native-suite` (**12/14 PASS**): `smoke`, `registers`, `remainder`, `extremes`, `casts_rt`, `trait_objects` (`--baseline` ve `-O3`).
- Kalan tek fark: `features` x2 (`rc=60`, `core::spawn_thread` — iş parçacıkları kapsam dışı).

## 5. Mevcut Hedeflerin Doğrulaması (7. Tur)

`python3 -B rattle/bootstrap/macos/rebuild_local.py -j 4` (sandbox dışında) — **başarıyla geçti** (6 dk 26 sn):

- 1., 2. ve 3. aşama derlendi ve `codesign --verify` geçti.
- `check_native.py` her üç aşamada da hem `--baseline` hem `-O3` ile tamamen geçti.
- 2. ve 3. aşama derleyicileri **bit bit aynı**: `bc57d09d907ba7aa507130716f836356bc3cdf7f3d7dda93b1948db1ce3a0f93`.
- Yeni derleyici `build/rattle` olarak güncellendi.

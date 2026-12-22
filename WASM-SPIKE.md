# Rattle WASM Spike Raporu (`wasm64`)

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

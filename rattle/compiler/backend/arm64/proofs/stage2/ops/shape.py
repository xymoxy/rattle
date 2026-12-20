# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Reads the facts that the prover prints for a goal that its tactic leaves open.

The prover prints what is known at the goal: facts in order, `branch` nodes with one `| inl way` or
`| inr way` line for each way, and `-- no longer known: a, b` lines for facts that went out of
scope. `parse` gives the tree of what is still known at the end, the same shape that a proof reads
as `known.NAME`, `known.NAME.branch` and `way.NAME`.
"""

import re
from dataclasses import dataclass, field


@dataclass
class Node:
    name: str
    text: str                      # the first line, after `name : `
    alts: list = field(default_factory=list)   # [(pattern, [Node])] when `text` ends in `branch :`

    @property
    def is_branch(self):
        return self.text.rstrip().endswith("branch :")


def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def parse_nodes(lines, i, indent):
    """Nodes at `indent`, from line `i` on, up to the first line that is less indented or closes a block."""
    nodes = []
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        ind = indent_of(line)
        s = line.strip()
        if ind < indent:
            break
        if ind == indent and s == "}":
            break
        if ind == indent and s.startswith("| "):
            break
        if ind > indent:
            raise SystemExit(f"unexpected indent at `{s[:60]}`")
        if s.startswith("-- as in the way before, through "):
            through = s[len("-- as in the way before, through "):].strip()
            nodes.append(Node("--inherit", through))
            i += 1
            continue
        if s.startswith("-- no longer known:"):
            for name in [x.strip() for x in s[len("-- no longer known:"):].split(",")]:
                for k in range(len(nodes) - 1, -1, -1):
                    if nodes[k].name == name:
                        del nodes[k]
                        break
            i += 1
            continue
        m = re.match(r"^([^\s:]+) : (.*)$", s)
        if not m:
            raise SystemExit(f"cannot read `{s[:80]}`")
        node = Node(m.group(1), m.group(2))
        i += 1
        if node.is_branch:
            while i < len(lines) and indent_of(lines[i]) == indent and lines[i].strip().startswith("| "):
                pat = lines[i].strip()[2:]
                children, i = parse_nodes(lines, i + 1, indent + 2)
                if children and children[0].name == "--inherit":
                    through = children[0].text
                    prev = node.alts[-1][1]
                    names = [c.name for c in prev]
                    children = prev[: names.index(through) + 1] + children[1:]
                node.alts.append((pat, children))
            if indent_of(lines[i]) != indent or lines[i].strip() != "}":
                raise SystemExit(f"branch `{node.name}` is not closed at line {i}: `{lines[i].strip()[:60]}`")
            i += 1
        nodes.append(node)
    return nodes, i


def parse(log_text, function):
    """The surviving facts at the first goal of `function`'s error in a log of the prover."""
    lines = log_text.split("\n")
    start = None
    for k, line in enumerate(lines):
        if line.startswith(f"error: `{function}` has goals that its tactic doesn't prove"):
            start = k
            break
    if start is None:
        raise SystemExit(f"no goal of `{function}` in the log")
    k = start + 1
    while not lines[k].startswith("      "):
        k += 1
    body = []
    while lines[k].startswith("      "):
        body.append(lines[k])
        k += 1
    nodes, _ = parse_nodes(body, 0, 6)
    return nodes

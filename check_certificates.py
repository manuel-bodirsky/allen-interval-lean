"""Recompute the finite certificates from rational endpoint orders using Python 3.

Run from any directory. The Lean proofs check the data independently.
"""

from collections import deque
from itertools import combinations, product
from pathlib import Path
import ast
import re


SOURCE = Path(__file__).resolve().parent / "Allen"
ATOMS = range(13)


def atom(x, y):
    """Equality is 0, forward P/M/O/D/S/F are 1..6, converses are 7..12."""
    l, r = x
    s, t = y
    if r < s:
        return 1
    if t < l:
        return 7
    if r == s:
        return 2
    if t == l:
        return 8
    if l == s:
        return 5 if r < t else 11 if t < r else 0
    if r == t:
        return 6 if s < l else 12
    if l < s:
        return 3 if r < t else 10
    return 9 if t < r else 4


def index(triple):
    a, b, c = triple
    return (13*a + b)*13 + c


def pack(values, width):
    return sum(value << (width*i) for i, value in enumerate(values))


def known(a):
    return 1 + (a - 1) % 6 if a else 0


def flip(a):
    return a + 6 if 1 <= a <= 6 else a - 6 if a else 0


def apply(table, a):
    if a == 0:
        return 0
    v = table[known(a) - 1]
    return v if a <= 6 else flip(v)


def numeric_cases(source, name):
    decl = source.split(f"def {name} : Nat → Nat\n", 1)[1].split("  | _", 1)[0]
    return [int(value, 16) for value in re.findall(r"=> (0x[0-9a-f]+)", decl)]


def enumerate_prefixes(triples):
    stages = [[()]]
    certificates = []
    for k in range(6):
        tests = [t for t in triples if max(map(known, t)) == k + 1]
        next_stage = []
        choices = []
        for prefix in stages[-1]:
            for a in ATOMS:
                q = prefix + (a,)
                bad = next((t for t in tests if tuple(apply(q, x) for x in t) not in triples), None)
                if bad is None:
                    choices.append(2197 + len(next_stage))
                    next_stage.append(q)
                else:
                    choices.append(index(bad))
        stages.append(next_stage)
        certificates.append(choices)
    return stages, certificates


def generating_words(tables):
    indices = {t: i for i, t in enumerate(tables)}
    identity = indices[tuple(range(1, 7))]
    generators = []
    words = {identity: []}
    by_image = sorted(range(len(tables)), key=lambda i: -len({apply(tables[i], a) for a in ATOMS}))
    for candidate in by_image:
        if candidate in words:
            continue
        generators.append(candidate)
        words = {identity: []}
        queue = deque([identity])
        while queue:
            i = queue.popleft()
            for g in generators:
                j = indices[tuple(apply(tables[g], x) for x in tables[i])]
                if j not in words:
                    words[j] = [g] + words[i]
                    queue.append(j)
    return generators, [words[i] for i in range(len(tables))]


def check():
    finite = (SOURCE / "Finite.lean").read_text()
    geometry = (SOURCE / "Geometry.lean").read_text()
    enum = (SOURCE / "Enumeration.lean").read_text()
    ten = (SOURCE / "TenHosts.lean").read_text()
    intervals = list(combinations(range(6), 2))
    witnesses = {}
    for x, y, z in product(intervals, repeat=3):
        witnesses[atom(x, y), atom(y, z), atom(x, z)] = pack((*x, *y, *z), 3)
    bits = sum(1 << index(t) for t in witnesses)
    slots = [0] * 2197
    for t, w in witnesses.items():
        slots[index(t)] = w
    assert f"(0x{bits:x} : Nat).testBit" in finite
    assert f"(0x{pack(slots,18):x} : Nat) >>>" in geometry

    stages, choices = enumerate_prefixes(witnesses)
    assert numeric_cases(finite, "stageSize") == list(map(len, stages))
    assert numeric_cases(finite, "stageWords") == [pack((pack(t, 4) for t in stage), 24) for stage in stages]
    assert numeric_cases(finite, "extensionWords") == [pack(row, 12) for row in choices]
    tables = stages[-1]
    generators, words = generating_words(tables)
    assert ast.literal_eval(enum.split("generators : List Nat := ", 1)[1].splitlines()[0]) == generators
    assert ast.literal_eval(enum.split("compositionWords : Array (List Nat) := #", 1)[1].split("private def action", 1)[0].strip()) == words

    idem = [p for p in tables if all(apply(p, apply(p, a)) == apply(p, a) for a in ATOMS)]
    masks = sorted({sum(1 << (a-1) for a in range(1, 7) if a in {apply(p, x) for x in ATOMS}) for p in idem})
    assert ast.literal_eval(finite.split("def images : List Nat := ", 1)[1].splitlines()[0]) == masks
    reps = {4:1, 8:1, 16:1, 32:1, 44:28, 45:29, 20:17, 24:17, 33:17, 36:17, 40:17}
    pairs = re.findall(r"\| (\d+) => \((\d+), (\d+)\)", ten.split("def renamePair :", 1)[1].split("| _", 1)[0])
    assert sorted(int(m) for m, i, j in pairs) == masks
    for m, i, j in pairs:
        m, i, j = int(m), int(i), int(j)
        def domain(mask):
            return {a for a in ATOMS if a == 0 or mask & (1 << (known(a) - 1))}
        source, target = domain(reps.get(m, m)), domain(m)
        assert {apply(tables[i], a) for a in source} == target
        assert all(apply(tables[j], apply(tables[i], a)) == a for a in source)
    print(f"{len(witnesses)} triangle types; {len(tables)} tables; {len(idem)} idempotents; "
          f"{len(masks)} masks; {len({reps.get(m, m) for m in masks})} representatives.")


if __name__ == "__main__":
    check()

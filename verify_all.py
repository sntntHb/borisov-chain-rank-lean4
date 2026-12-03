#!/usr/bin/env python3
"""
Independent pure-stdlib adversarial verification for Borisov's Problem 3.11
(The Lyapin's Notebook, arXiv:2604.04763, Section 3 / Unsolved Science FORM-21599):
  S = <a, t, s | s t a = a, s t t = t, s a = s, a t = t>.
"""
from __future__ import annotations

import itertools
import random
from typing import Tuple

NF = Tuple[int, int, Tuple[str, ...]]  # (tCount, aCount, tail of 'S' | 'B')


def red_word(w: str) -> str:
    rules = (("sta", "a"), ("stt", "t"), ("sa", "s"), ("at", "t"))
    while True:
        for lhs, rhs in rules:
            idx = w.find(lhs)
            if idx != -1:
                w = w[:idx] + rhs + w[idx + len(lhs):]
                break
        else:
            return w


def act_t(x: NF) -> NF:
    return (x[0] + 1, x[1], x[2])


def act_a(x: NF) -> NF:
    return x if x[0] > 0 else (0, x[1] + 1, x[2])


def act_st(x: NF) -> NF:
    return (0, 0, ("B",) + x[2]) if (x[0] == 0 and x[1] == 0) else x


def act_s(x: NF) -> NF:
    p, q, u = x
    if p == 0:
        return (0, 0, ("S",) + u)
    if p == 1:
        return (0, q, u) if q > 0 else (0, 0, ("B",) + u)
    return (p - 1, q, u)


def mul(x: NF, y: NF) -> NF:
    res = y
    for tok in reversed(x[2]):
        res = act_s(res) if tok == "S" else act_st(res)
    for _ in range(x[1]):
        res = act_a(res)
    for _ in range(x[0]):
        res = act_t(res)
    return res


def to_word(x: NF) -> str:
    return "t" * x[0] + "a" * x[1] + "".join("s" if c == "S" else "st" for c in x[2])


def bal(x: NF) -> int:
    return x[2].count("S") - x[0]


def verify_confluence() -> None:
    rules = [("sta", "a"), ("stt", "t"), ("sa", "s"), ("at", "t")]
    for l1, r1 in rules:
        for l2, r2 in rules:
            for k in range(1, min(len(l1), len(l2))):
                if l1.endswith(l2[:k]):
                    assert red_word(r1 + l2[k:]) == red_word(l1[:-k] + r2)
            if len(l1) >= len(l2) and l2 in l1 and (l1, r1) != (l2, r2):
                i = l1.find(l2)
                assert red_word(r1) == red_word(l1[:i] + r2 + l1[i + len(l2):])


def verify_small_exhaustive() -> None:
    rules = ("sta", "stt", "sa", "at")
    checked = 0
    for L in range(1, 13):
        for tup in itertools.product("ats", repeat=L):
            w = "".join(tup)
            if any(lhs in w for lhs in rules):
                continue
            checked += 1
            assert red_word(w + w) != w, f"Idempotent found: {w}"
    assert checked > 2000, f"Too few checked: {checked}"
    print(f"Exhaustive normal-form check (len <= 12): {checked} words, 0 idempotents.")


def verify_random_algebra() -> None:
    rng = random.Random(20261203)
    genA: NF = (0, 1, ())
    genT: NF = (1, 0, ())
    genS: NF = (0, 0, ("S",))

    assert mul(mul(genS, genT), genA) == genA
    assert mul(mul(genS, genT), genT) == genT
    assert mul(genS, genA) == genS
    assert mul(genA, genT) == genT

    def rand_nf() -> NF:
        while True:
            p = rng.randint(0, 5)
            q = rng.randint(0, 4)
            u = tuple(rng.choice(["S", "B"]) for _ in range(rng.randint(0, 6)))
            if p + q + len(u) > 0:
                return (p, q, u)

    for _ in range(25000):
        x, y, z = rand_nf(), rand_nf(), rand_nf()
        assert to_word(mul(x, y)) == red_word(to_word(x) + to_word(y))
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
        assert bal(mul(x, y)) == bal(x) + bal(y)
        assert mul(x, x) != x


def verify_infinite_chain() -> None:
    N = 26
    chain: list[NF] = [(k, 1, ("S",) * k) for k in range(N)]
    for i in range(N):
        wi = to_word(chain[i])
        assert wi == ("t" * i + "a" + "s" * i)
        assert red_word(wi) == wi
        for j in range(i + 1, N):
            assert mul(chain[j], chain[i]) == chain[j]
            assert mul(chain[i], chain[j]) == chain[j]
            assert chain[i] != chain[j]
            wj = to_word(chain[j])
            assert red_word(wj + wi) == wj
            assert red_word(wi + wj) == wj


def main() -> None:
    verify_confluence()
    verify_small_exhaustive()
    verify_random_algebra()
    verify_infinite_chain()
    print("ALL VERIFICATIONS PASSED")


if __name__ == "__main__":
    main()

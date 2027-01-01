"""Verify the data in PrimeWalks.html offline. Run python verify_prime_walks.py
with Python 3.10+ and the standard library. Theorem C, Sections 2, 4 and 7:
https://isitsolved.com/journal/2612.02141/odd-coplanar-vector-cycles-in-three-dimensions

Addendum: https://github.com/JonRad2001/coplanar-odd-cycles/blob/main/Composite.md
This checks the finite arithmetic for both views. The proof for all planes
is in the preprint and addendum. No JavaScript engine is needed.
"""

import json
import re
from collections import Counter
from math import isqrt
from pathlib import Path


def check(ok, *info):
    if not ok:
        raise ValueError(info)


def data(page, key):
    pattern = rf'<script type="application/json" id="{key}">(.*?)</script>'
    block, = re.findall(pattern, page, re.S)
    return json.loads(block)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def verify(p, hits, e, n, B, C, primes):
    # B and C in the file are numerators with denominator c.
    t = 2*p
    check(all(type(q) is int for q in hits), p, "integer primes")
    # Independent first-hit check via Euler's criterion. Zero is eligible.
    first = [next(q for q in primes if q % 8 == i and pow(-t, (q-1)//2, q) in (0, 1))
             for i in (3, 5, 7)]
    check(hits == first, p, "first eligible primes", hits, first)
    a3, a5, a7 = first
    r = min(a3, max(a5, a7))
    d = 1 if r == a3 else min(a5, a7)
    return verify_vectors(t, r, d, e, n, B, C)


def verify_vectors(t, r, d, e, n, B, C):
    check(all(len(v) == 3 and all(type(x) is int for x in v)
              for v in (e, n, B, C)), t, "integer triples")
    s, c = (r-d)//2, (r+d)//4
    check(s > 0 and c > 0 and s+2*c == r and s*s+r*d == 4*c*c, t, "counts")
    check(dot(e, e) == t and dot(n, n) == r*d and dot(e, n) == 0, t, "frame")
    for vector, sign in ((B, 1), (C, -1)):
        check([2*x+s*y for x, y in zip(vector, e)] == [sign*z for z in cross(n, e)],
              t, "construction", vector)
    steps = [[c*x for x in e]]*s + [B]*c + [C]*c
    origin = (0, 0, 0)
    position = origin
    visited = set()
    for i, v in enumerate(steps, 1):
        check(dot(v, v) == t*c*c and dot(v, n) == 0, t, "step", i)
        visited.add(position)
        position = tuple(x+y for x, y in zip(position, v))
        check(dot(position, n) == 0, t, "point", i)
    check(position == origin and len(visited) == r, t, "closure or repeated point")
    return r


def verify_composite(P, r, e, n, B, C, primes):
    # Theorem C itself assumes an odd prime. Here m = 5P is composite.
    check(type(P) is int and P > r and all(P % k for k in range(2, isqrt(P)+1)),
          "prime P", P)
    check(type(r) is int and r in primes and r % 40 in (11, 19), "prime r", r)
    m, t = 5*P, 10*P
    check(P % 210 == 37 and m % 1050 == 185, "progression", P)
    # P = 37 uses its own explicit witness, not the extra progression at r.
    check((P+2) % r == (6 if P == 37 else 0), "condition at r", P)
    hits = [q for q in primes if q <= r and pow(-t, (q-1)//2, q) in (0, 1)]
    check(hits == [5, 7, r], "eligible primes through r", P, hits)
    a3, a5, a7 = [next(q for q in hits if q % 8 == i) for i in (3, 5, 7)]
    value = min(a3, max(a5, a7))
    check(value == 7 and [(-t) % q for q in (3, 5, 7)] == [2, 0, 1], "expression", P)

    # At any shorter odd length the squarefree normal parameter D would
    # be a product of eligible primes below r and congruent to 3 mod 8.
    products = [1]
    for q in hits[:-1]:
        products += [q*v for v in products]
    check([v for v in products if v % 8 == 3] == [35], "normal candidates", P)
    # For D = 35, (normal cross step)/(5*ell) would have squared norm E.
    E, rem = divmod(35*t, 25)
    check(rem == 0 and E == 14*P and (-E) % 5 == 2, "second test", P)
    check((-E) % 5 not in {x*x % 5 for x in range(5)}, "obstruction", P)
    verify_vectors(t, r, 1, e, n, B, C)
    print(f"m={m}, t={t}: expression {value}, minimum {r}, difference {r-value}")


def main():
    page = Path(__file__).with_name("PrimeWalks.html").read_text(encoding="utf-8")
    primes = [p for p in range(3, 5000, 2) if all(p % k for k in range(2, isqrt(p)+1))]
    rows = data(page, "cases")
    check([row[0] for row in rows] == primes and all(type(row[0]) is int for row in rows),
          "prime list")
    lengths = {row[0]: verify(*row, primes) for row in rows}
    check(lengths[5] == 7 and lengths[11] == 11 and lengths[29] == 31, "examples")

    space = data(page, "spatial")
    check(len(space) == 5 and all(len(v) == 3 and all(type(x) is int for x in v)
                                  and dot(v, v) == 10 for v in space),
          "spatial lengths")
    check(all(sum(coords) == 0 for coords in zip(*space)), "spatial return")
    check(dot(cross(space[0], space[1]), space[2]) == -18, "spatial determinant")

    largest = max(lengths.values())
    leaders = [p for p in primes if lengths[p] == largest]
    check((len(lengths), largest, leaders) == (668, 67, [3761]), "displayed maximum")
    print(f"Verified {len(rows)} odd primes, {sum(lengths.values())} planar steps and "
          f"{len(rows)} returns.")
    print("Minimum -> frequency:", dict(sorted(Counter(lengths.values()).items())))
    print("Largest minimum:", largest, "at", leaders)
    print("Five spatial steps at t = 10 verified.")
    extra = data(page, "composites")
    check([row[:2] for row in extra] == [[37, 11], [63667, 19], [25777747, 59]],
          "composite examples")
    for row in extra:
        verify_composite(*row, primes)
    print("All checks passed.")


if __name__ == "__main__":
    main()

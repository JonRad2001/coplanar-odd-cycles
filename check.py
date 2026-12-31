"""Exact finite checks for 'Odd coplanar vector cycles in three dimensions'.

Python 3.10+, standard library only. Run with python check.py. No file I/O.
The existence and minimality theorems do not depend on these computations.
"""
from itertools import combinations_with_replacement, permutations, product
from math import gcd, isqrt

O = (0, 0, 0)
TYPES = ((0, 1, 1), (1, 0, 1), (1, 1, 0))


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def scale(k, v):
    return tuple(k * x for x in v)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm(v):
    return dot(v, v)


def cross(a, b):
    return tuple(a[i-2] * b[i-1] - a[i-1] * b[i-2] for i in range(3))


def primitive(v):
    g = gcd(*v)
    r = tuple(x // g for x in v)
    return r if r > O else scale(-1, r)


def primes(n):
    return [p for p in range(3, n+1, 2)
            if all(p % d for d in range(2, isqrt(p)+1))]


def square(a, q):
    # Include zero as required in Theorem C.
    return any((i*i - a) % q == 0 for i in range(q))


def verify_list(t, n, terms, k):
    edges = [v for count, v in terms for _ in range(count)]
    check(len(edges) == k and k % 2, ("length", t, terms))
    check(all(norm(v) == t and dot(v, n) == 0 for v in edges), ("geometry", t))
    check(add(*edges) == O, ("sum", t, terms))
    # Printed order for the diagrams. Also check every pair for a chord.
    points = [O]
    for v in edges[:-1]:
        points.append(add(points[-1], v))
    check(len(set(points)) == k, ("repeated vertex", t))
    for j in range(k):
        for i in range(j):
            dist = norm(add(points[j], scale(-1, points[i])))
            check((dist == t) == (j-i in (1, k-1)), ("chord", t, i, j))


def construction(m, R, d, n, e, expected):
    s, c = (R-d)//2, (R+d)//4
    check((R*d) % 8 == 3 and R > d and s+2*c == R, ("parameters", R, d))
    check(s*s + R*d == 4*c*c and s % 2 and c % 2, ("identity", R, d))
    check(dot(n, e) == 0 and norm(e) == 2*m and norm(n) == R*d, ("frame", m))
    w = cross(n, e)
    pair = [add(scale(-s, e), scale(sign, w)) for sign in (1, -1)]
    check(all(x % 2 == 0 for v in pair for x in v), ("half step", m))
    A = scale(c, e)
    B, C = [tuple(x//2 for x in v) for v in pair]
    check(2*m*c*c == expected, ("scale", m))
    verify_list(expected, n, [(s, A), (c, B), (c, C)], R)
    print(f"  t={expected}, length {R}: {s}*{A} + {c}*{B} + {c}*{C}")


def residue_examples():
    for p, r in [(5, 7), (11, 11)]:
        eligible = [q for q in primes(r) if square(-2*p, q)]
        check(eligible == {5: [5, 7], 11: [11]}[p], ("eligibility", p))
    # The prime pairs below need only satisfy the displayed tests, not
    # every auxiliary choice of residue in the Dirichlet argument.
    for R, d, factors, n, e, t in [
        (7, 5, (17,), (1, 3, 5), (0, -5, 3), 306),
        (11, 1, (71,), (1, 1, 3), (6, 9, -5), 1278),
        (13, 7, (41,), (1, 3, 9), (3, 8, -3), 2050),
        (17, 3, (23, 107), (1, 1, 7), (17, 67, -12), 123050),
    ]:
        m = 1
        for p in factors:
            check(p > R and p in primes(p) and p % 3 == 2, ("prime", p))
            check(square(-R*d, p) and (R*d) % p, ("test at m", p))
            m *= p
        for q in primes(R):
            check(square(-2*m, q) == (R*d % q == 0), ("test at small q", R, q))
        construction(m, R, d, n, e, t)
    check(not square(-2, 5) and not square(-2, 7), "shared-prime example")
    check(not square(-30, 7), "D=35 at t=30")


def small_plane_tests():
    """Compare Proposition 4 and Lemma 5 against direct integral enumeration."""
    def squarefree(n):
        return all(n % (i*i) for i in range(3, isqrt(n)+1, 2))

    def representatives(n):
        # All nonnegative a <= b <= c, modulo signs and permutations.
        for a in range(isqrt(n//3)+1):
            for b in range(a, isqrt((n-a*a)//2)+1):
                c = isqrt(n-a*a-b*b)
                if a*a + b*b + c*c == n:
                    yield (a, b, c)

    normals = {D: list(representatives(D)) for D in range(3, 300, 8) if squarefree(D)}
    odd_primes = primes(299)
    count = hits = 0
    for m in range(1, 200, 2):
        if not squarefree(m):
            continue
        # Simultaneous signed permutations let us normalize the normal but
        # not the step. Include the full orbit of each step representative.
        steps = {v for a in representatives(2*m) for p in permutations(a)
                 for v in product(*[(x, -x) for x in p])}
        for D, ns in normals.items():
            U = gcd(m, D)
            M, V = m//U, D//U
            tests = [(V, -2*m), (M, -D), (U, -2*M*V)]
            predicts = all(a % q and square(a, q) for j, a in tests
                           for q in odd_primes if j % q == 0)
            found = any(a*x + b*y + c*z == 0 for a, b, c in ns for x, y, z in steps)
            check(found == predicts, ("plane test", m, D, found, predicts))
            count += 1
            hits += found
    check((count, hits) == (2511, 811), ("plane totals", count, hits))
    print(f"Plane tests: {hits} admissible pairs among {count} checked.")


def four_directions():
    a, b, c, d = (1, 5, -2), (2, -5, 1), (-5, -1, 2), (5, -2, -1)
    verify_list(30, (1, 1, 3), [(4, a), (3, c), (3, b), (1, d)], 11)
    a, b, c, d = (8, -1, -1), (-5, -5, 4), (-1, 7, -4), (-7, 4, -1)
    verify_list(66, (1, 3, 5), [(3, a), (2, c), (1, d), (3, b)], 9)
    construction(33, 7, 5, (1, 3, 5), a, 594)
    # Exhaust both signs of x, all y >= 0, then every six-term multiset.
    X = [x for x in range(-66, 67) if (x-66) % 7 == 0
         and any(x*x + 35*y*y == 66**2 for y in range(isqrt(66**2//35)+1))]
    check(X == [-46, -39, -11, 59, 66], ("dot products", X))
    vals = [(66-x)//7 for x in X]
    rows = [r for r in combinations_with_replacement(vals, 6) if sum(r) == 66]
    check(rows == [(16, 16, 16, 16, 1, 1), (16, 16, 11, 11, 11, 1),
                   (11, 11, 11, 11, 11, 11)], ("multisets", rows))
    print("  t=66, possible rows:", rows)


def unoriented(t):
    # Lexicographic sign convention. No division by the vector's content.
    box = range(-isqrt(t), isqrt(t)+1)
    return [v for v in product(box, repeat=3) if v > O and norm(v) == t]


def plane_minimum(lines, limit):
    # Breadth by length, allowing repeated steps in both orientations.
    steps = lines + [scale(-1, v) for v in lines]
    states = {O}
    for length in range(1, limit+1):
        states = {(x+a, y+b, z+c) for x, y, z in states for a, b, c in steps}
        if length % 2 and O in states:
            return length
    return None


def exhaustive(t, bound, expected_triple, counts):
    lines = unoriented(t)
    groups = [[v for v in lines if tuple(x % 2 for x in v) == kind] for kind in TYPES]
    check(sum(map(len, groups)) == len(lines), ("parity", t))
    triples, planes = [], set()
    for a, b, c in product(*groups):
        ab = cross(a, b)
        if dot(ab, c):
            continue
        planes.add(primitive(ab))
        # The three first coordinates are odd signed minors. Dividing by
        # their gcd removes the common normal component as well.
        coeffs = cross(b, c)[0], cross(c, a)[0], ab[0]
        check(all(x % 2 for x in coeffs), ("minors", t))
        check(add(*(scale(s, v) for s, v in zip(coeffs, (a, b, c)))) == O, "relation")
        triples.append(sum(map(abs, coeffs)) // gcd(*coeffs))
    check((len(lines), len(triples), len(planes)) == counts, ("enumeration totals", t))
    best3 = min(triples, default=None)
    check(best3 == expected_triple, ("three lines", t, best3))
    if bound is None:
        check(not planes, ("unexpected plane", t))
        best = None
    else:
        minima = [plane_minimum([v for v in lines if not dot(h, v)], bound) for h in planes]
        best = min((k for k in minima if k is not None), default=None)
        check(best == bound, ("all lines", t, best))
    print(f"{t:4} {len(lines):6} {len(triples):8} {len(planes):7} {str(best3):>6} {str(best):>5}")


def main():
    print("Exact three-direction witnesses")
    construction(5, 7, 5, (5, 3, -1), (0, -1, -3), 90)
    construction(11, 11, 1, (3, 1, 1), (-2, 3, 3), 198)
    residue_examples()
    four_directions()
    print("   t  lines  triples  planes  best3     f")
    for args in [(10, None, None, (12, 0, 0)), (22, None, None, (12, 0, 0)),
                 (30, 11, 21, (24, 24, 12)), (66, 9, 25, (48, 48, 24)),
                 (90, 7, 7, (60, 120, 36)), (198, 11, 11, (60, 12, 12))]:
        exhaustive(*args)
    small_plane_tests()
    print("All checks passed.")


if __name__ == "__main__":
    main()

"""Verify the three fixed examples from Composite.md with integer arithmetic."""

from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def check(r, P, m, n, e, s, c, A, B_plus, B_minus):
    def require(condition, label):
        if not condition:
            raise ValueError(f"Failed {label} for m={m}")

    t = 2 * m
    require(prime(P) and prime(r) and P > r > 7, "primes")
    require(m == 5 * P and P % 210 == 37 and m % 1050 == 185, "progression")
    require(r % 40 in (11, 19), "prime length class")
    if m == 185:
        require((P + 2) % r == 6, "exception at 185")
    else:
        require((P + 2) % r == 0, "prescribed residue")
    require((-14 * P) % 5 == 2, "second test at five")

    # Use Euler's criterion for units and allow zero as well.
    eligible = [q for q in range(3, r + 1, 2)
                if prime(q) and pow(-t, (q - 1) // 2, q) in (0, 1)]
    require(eligible == [5, 7, r], "eligible primes through r")
    a3, a5, a7 = (min(q for q in eligible if q % 8 == i) for i in (3, 5, 7))
    threshold = min(a3, max(a5, a7))
    require(threshold == 7, "first threshold")

    require(dot(n, n) == r and dot(n, e) == 0 and dot(e, e) == t, "frame")
    require(s > 0 and c > 0 and s + 2 * c == r and s**2 + r == 4 * c**2, "counts")
    nx, ny, nz = n
    x, y, z = e
    cross = (ny*z - nz*y, nz*x - nx*z, nx*y - ny*x)
    require(A == tuple(c * u for u in e), "A")
    for sign, B in ((1, B_plus), (-1, B_minus)):
        twice_B = tuple(-s*u + sign*w for u, w in zip(e, cross, strict=True))
        require(tuple(2 * v for v in B) == twice_B, "twice B")
    for v in (A, B_plus, B_minus):
        require(dot(n, v) == 0 and dot(v, v) == t * c**2, "scaled step")
    columns = zip(A, B_plus, B_minus, strict=True)
    require(all(s*u + c*v + c*w == 0 for u, v, w in columns), "closure")
    print(f"OK  m={m}  t={t}  threshold={threshold}  steps={r}  divisor={c}")


if __name__ == "__main__":
    # r, P, m, normal, e, s, c, then the three vectors before division by c.
    check(11, 37, 185, (1, 1, 3), (9, 15, -8), 5, 3,
          (27, 45, -24), (-49, -20, 23), (4, -55, 17))
    check(19, 63667, 318335, (1, 3, 3), (39, -570, 557), 9, 5,
          (195, -2850, 2785), (1515, 2345, -2850), (-1866, 2785, -2163))
    check(59, 25777747, 128888735, (1, 3, 7), (15909, -305, -2142), 29, 15,
          (238635, -4575, -32130), (-232826, 61175, 7043), (-228535, -52330, 55075))

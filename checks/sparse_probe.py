"""Exact finite checks for sparse.tex. Run python -B checks/sparse_probe.py.

All matrix calculations use rationals. Logarithms use bounded series tails.
The equality cases are verified by integer powers, independently of the
logarithm enclosures. No asymptotic claim follows from these examples.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm, prod
import json


class Interval:
    """Closed rational intervals. Only division away from zero is used."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    def __add__(self, other):
        t = interval(other)
        return Interval(self.lo + t.lo, self.hi + t.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        t = interval(other)
        products = [x * y for x in (self.lo, self.hi) for y in (t.lo, t.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        t = interval(other)
        assert t.lo * t.hi > 0
        return self * Interval(1 / t.hi, 1 / t.lo)

    def contains_zero(self):
        return self.lo <= 0 <= self.hi


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


@lru_cache(None)
def log(x):
    """Enclose log(x) by reducing to [1,2] and expanding 2 atanh(t)."""
    x = F(x)
    assert x > 0
    if x < 1:
        return -log(1 / x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    t = (x - 1) / (x + 1)
    assert 0 <= t <= F(1, 3)
    terms = 24
    lo = sum(2 * t ** j / j for j in range(1, 2 * terms, 2))
    tail = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    scale = 1 << 80
    result = Interval(F((scale * lo) // 1, scale), F(-(-scale * (lo + tail) // 1), scale))
    return result + k * log(2) if k else result


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col) if x and y)
             for col in cols] for row in a]


def inverse(matrix):
    n = len(matrix)
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    rows = [list(map(F, row + unit)) for row, unit in zip(matrix, eye)]
    det = F(1)
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        pivot = rows[j][j]
        det *= pivot if j == k else -pivot
        rows[j] = [x / pivot for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[j])]
    inv = [row[n:] for row in rows]
    assert multiply(matrix, inv) == eye
    return abs(det), inv


def resolvents(M, z, H2):
    """Check both the matrix identity and the Laplacian trace integrand."""
    ids = range(len(M))
    L = [[(z[i] if i == j else 0) - M[i][j] for j in ids] for i in ids]
    for s in (F(0), F(1, 3), F(5)):
        det, inv = inverse([[M[i][j] + s * (i == j) for j in ids] for i in ids])
        if not s:
            det_m = det
        d = [x + s for x in z]
        rem = multiply(multiply(L, inv), L)
        for i in ids:
            for j in ids:
                assert d[i] * d[j] * inv[i][j] == d[i] * (i == j) + L[i][j] + rem[i][j]
        full = sum(H2[i][j] * inv[i][j] for i in ids for j in ids)
        first = sum(H2[i][i] / d[i] for i in ids)
        second = sum(M[i][j] * (H2[i][i] / d[i] ** 2 + H2[j][j] / d[j] ** 2
                                - 2 * H2[i][j] / (d[i] * d[j]))
                     for i, j in combinations(ids, 2))
        last = sum(H2[i][j] * rem[i][j] / (d[i] * d[j]) for i in ids for j in ids)
        assert full == first + second + last and min(second, last) >= 0
    return det_m


def classify(rows, cols, inv, H, r):
    """Find plane components by incidence, without relying on their order."""
    ids = set(range(len(rows)))
    v = int(r * r - r + 1)
    near = [set().union(*(rows[i] for i in col)) for col in cols]
    good = {j for j in ids if len(cols[j]) == r and all(len(rows[i]) == r for i in cols[j])
            and all(len(cols[j] & cols[k]) == 1 for k in near[j] - {j})}
    for j in good:
        assert len(near[j]) == v
        assert H[j] == [int(k in near[j]) for k in range(len(cols))]
    unseen, plane = ids.copy(), set()
    while unseen:
        todo, component = [min(unseen)], set()
        for j in todo:
            if j in unseen:
                unseen.remove(j)
                component.add(j)
                todo.extend(near[j] & unseen)
        lines = set().union(*(cols[j] for j in component))
        assert len(lines) == len(component)
        if len(component) == v and component <= good:
            assert all(len(rows[i] & rows[k]) == 1 for i, k in combinations(lines, 2))
            for j in component:
                for i in lines:
                    assert inv[j][i] == (int(j in rows[i]) - 1 / r) / (r - 1)
            plane.update(component)
    witnesses = [j for j in good - plane if near[j] <= good]
    for j in witnesses:
        assert any(len(near[j] ^ near[k]) >= 2 for k in near[j])
    bad_degree = sum(len(cols[j]) for j in ids - good)
    assert len(ids - plane) <= r * bad_degree + len(witnesses)
    return len(plane) // v, bad_degree, len(witnesses)


def check(rows, density, expected_planes=0):
    n = len(rows)
    ids = range(n)
    r = F(density)
    a, R = r - 1, r * r
    v = R - a
    cols = [{i for i in ids if j in rows[i]} for j in ids]
    d, b = list(map(len, rows)), list(map(len, cols))
    w = sum(d)
    assert w == sum(b) and r >= 3
    det, inv = inverse([[int(j in row) for j in ids] for row in rows])
    denominator = lcm(*(x.denominator for row in inv for x in row))
    tau = sum(map(sum, inv))
    assert det.denominator == 1 and det % denominator == denominator % tau.denominator == 0
    t = [r / degree for degree in d]
    z = [r * degree for degree in b]
    M = [[sum((t[i] for i in u & col), F(0)) for col in cols] for u in cols]
    assert list(map(sum, M)) == z and sum(M[j][j] for j in ids) == r * n
    H = [[M[i][j] - a * (i == j) for j in ids] for i in ids]
    H2 = multiply(H, H)
    det_m = resolvents(M, z, H2)
    assert det_m == det ** 2 * prod(t)

    def f(x):
        return ((x - a) / a - log(x / a)) / (x - a) ** 2

    def slope(x):
        # -f'(x), also the integrated diagonal squared denominator.
        return (2 * f(x) - 1 / (a * x)) / (x - a)

    c = f(R)
    lam = R * slope(R) / c
    omega = lam * (lam * (v / R - F(1, 4)) - 1 / r)
    rho = (r * log(r) - a) / a ** 2
    assert rho.lo >= 3 / (2 * (r + 2)) > (3 * r - 2) / (6 * a ** 2) >= (r * f(r)).hi
    mu = rho - r * f(r)
    assert F(2, 3) <= lam.lo <= lam.hi < 1 and min(c.lo, omega.lo, mu.lo) > 0
    ell2 = log(a) + log(R / a) / v
    derivative = 1 / a + (2 / r - 1 / a) / v - (2 * r - 1) * log(R / a) / v ** 2
    assert derivative.lo > 0 and (derivative - (1 / r + c * (v * lam / r - 1))).contains_zero()
    assert (derivative - (2 / r - 1 / a + (2 * r - 1) * c)).contains_zero()
    assert (ell2 - (log(a) + 1 / a - c * v)).contains_zero()

    row_cost = sum((1 - x) ** 2 / x for x in t)
    column_cost = paid = cross = diagonal = Interval(0)
    for j, col in enumerate(cols):
        m = M[j][j]
        Q = m * m - r * m + a * a + b[j]
        U = sum((t[i] - 1) ** 2 for i in col)
        E = sum(2 * t[i] * t[k] * (len(rows[i] & rows[k]) - 1)
                for i, k in combinations(col, 2))
        assert H2[j][j] == Q - U + E and E >= 0
        y = b[j] - r
        factor = 1 + lam * y / r
        rhs = c * (v + r * (m - r) + (1 - v * lam / r) * y + omega * y ** 2 / factor)
        if y or m != r:
            assert (f(z[j]) * Q - rhs).lo > 0
        else:
            assert Q == v and z[j] == R
        column_cost += c * omega * y ** 2 / factor
        paid += f(z[j]) * U
        cross += f(z[j]) * E
        diagonal += f(z[j]) * H2[j][j]
    if row_cost:
        assert (sum(1 / x - 1 + log(x) for x in t) - mu * row_cost - paid).lo > 0

    # Integrate the pair terms exactly via the divided difference of f.
    T = Interval(0)
    for j, k in combinations(ids, 2):
        if not M[j][k]:
            continue
        x, y = z[j], z[k]
        if x == y:
            pair = slope(x) * (H2[j][j] + H2[k][k] - 2 * H2[j][k])
        else:
            pair = (slope(x) * H2[j][j] + slope(y) * H2[k][k]
                    - 2 * H2[j][k] * (f(x) - f(y)) / (y - x))
        assert pair.lo >= 0
        T += M[j][k] * pair
    residual = n * (log(a) + 1 / a) - log(det_m) - diagonal - T
    degree_loss = mu * row_cost + column_cost + cross
    loss = degree_loss + T
    gap = n * ell2 + derivative * (w - n * r) - 2 * log(det)
    planes = 0
    if r.denominator == 1:
        planes, bad_degree, witnesses = classify(rows, cols, inv, H, r)
        # The first three losses pay for bad-column degrees. Each of the
        # remaining witnesses uses a pair charged at most twice in T.
        cost = max(R * (r + 1) ** 2 / mu.lo, (r + 1) ** 2 / (c * omega).lo, r / (2 * c.lo))
        assert bad_degree <= cost * degree_loss.lo and witnesses * slope(R).lo <= T.lo
        bound = max(r * cost, 1 / slope(R).lo)
        assert n - v * planes <= bound * loss.lo
        if max(b) <= r:
            delta = min(1 / (2 * bound), ell2.lo / 2 - log(r * a).hi / v)
            assert delta > 0 and log(denominator).hi <= n * (ell2.lo / 2 - delta)
    assert planes == expected_planes
    if v * planes == n:
        assert set(d + b) == {r}
        assert det ** 2 == (R * a ** int(v - 1)) ** planes
        assert denominator == r * a and tau == n / r
        assert residual.contains_zero() and gap.contains_zero() and loss.lo == loss.hi == 0
    else:
        assert min(residual.lo, loss.lo, (gap - loss).lo) > 0
    return {"n": n, "ones": w, "r": str(r), "max_row": max(d), "max_col": max(b),
            "abs_det": int(det), "inverse_den": denominator, "sum_inverse": str(tau),
            "both_positive": min(map(sum, inv)) > 0 and min(map(sum, zip(*inv))) > 0,
            "plane_blocks": planes, "noncommuting": any(M[i][j] and b[i] != b[j]
                                                         for i, j in combinations(ids, 2)),
            "twice_log_gap_lower": str(F((gap.lo * 10**6) // 1, 10**6)) if v*planes!=n else "0"}


def cyclic(n, offsets):
    return [{(i + j) % n for j in offsets} for i in range(n)]


def probe():
    if not __debug__:
        raise RuntimeError("Checks require assertions. Remove -O or -OO.")
    fano = cyclic(7, (0, 1, 3))
    minus = [row.copy() for row in fano]
    minus[0].remove(0)
    plus = [row.copy() for row in fano]
    plus[0].add(2)
    hub = [set(range(11))] + [{0, i} for i in range(1, 11)]
    hub[1].add(2)
    hub[3].add(4)
    mixed = cyclic(8, (0, 1, 3))
    for i in range(4):
        mixed[i].add(i + 2)
    blocks = fano + [{j + 7 for j in row} for row in minus]
    permuted = [{(5 * j + 1) % 14 for j in row} for row in blocks[3:] + blocks[:3]]
    return {
        "fano": check(fano, 3, 1),
        "two_fano": check(fano + [{j + 7 for j in row} for row in fano], 3, 2),
        "permuted_mixed_components": check(permuted, 3, 1),
        "plane_order_3": check(cyclic(13, (0, 1, 3, 9)), 4, 1),
        "deleted_incidence": check(minus, 3),
        "added_incidence": check(plus, 3),
        "regular_linear": check(cyclic(8, (0, 1, 3)), 3),
        "irregular_hubs": check(hub, 3),
        "dense": check(cyclic(8, range(1, 8)), 7),
        "dense_degree_17": check(cyclic(18, range(1, 18)), 17),
        "fractional_density": check(mixed, F(7, 2)),
        "triangular": check([set(range(i, 10)) for i in range(10)], F(11, 2)),
    }


if __name__ == "__main__":
    print(json.dumps(probe(), indent=2))

"""Compute the degree-nine coefficients by the finite recurrence in Roadmap/MockModularity.md.

All q-exponents are represented as integers in units of 1/1080. The calculation
uses rational arithmetic and compares each of the ten independent rows with the
problem statement. The analytic and formal truncation bounds are separate from
this executable check.
"""

from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush

UNIT = 1080
MODE_BOUND = 100


def exponent(numerator, denominator=1):
    value, remainder = divmod(UNIT * numerator, denominator)
    if remainder:
        raise ValueError(f"{numerator}/{denominator} is outside the exponent lattice")
    return value


def add(poly, degree, value):
    if not value:
        return
    result = poly.get(degree, 0) + value
    if result:
        poly[degree] = result
    else:
        poly.pop(degree, None)


def add_shift(out, source, shift, scalar, upper):
    for degree, value in source.items():
        if degree + shift <= upper:
            add(out, degree + shift, scalar * value)


def add_product(out, left, right, scalar, upper):
    for i, x in left.items():
        for j, y in right.items():
            if i + j <= upper:
                add(out, i + j, scalar * x * y)


def theta(n, residue, upper):
    return {
        p: {exponent(p*p, 2*n): 1}
        for p in range(-MODE_BOUND, MODE_BOUND + 1)
        if (p - residue) % n == 0 and exponent(p*p, 2*n) <= upper
    }


def solve_deck(rhs, k, upper):
    """Solve U_p - q^(p-k/2) U_(p-k) = rhs_p with the prescribed zero modes."""
    out = {}
    if k == 0:
        assert not rhs.get(0), "nonzero constant term in degree zero"
        for p, poly in rhs.items():
            result = out.setdefault(p, {})
            shift = exponent(abs(p))
            for n, value in poly.items():
                start = n if p > 0 else n + shift
                sign = 1 if p > 0 else -1
                for degree in range(start, upper + 1, shift):
                    add(result, degree, sign * value)
        return {p: poly for p, poly in out.items() if poly}

    for p in range(-MODE_BOUND, MODE_BOUND + 1):
        representative = (p + (k - 1)//2) % k - (k - 1)//2
        if p > representative:
            indices, sign = range(representative + k, p + 1, k), 1
        else:
            indices, sign = range(p + k, representative + 1, k), -1
        result = {}
        for s in indices:
            add_shift(result, rhs.get(s, {}), exponent(p*p - s*s, 2*k), sign, upper)
        if result:
            out[p] = result
    return out


def rays(rows, height):
    """One finite period of slopes, in the order of application."""
    result = {}
    for h in range(1, height):
        for mode in range((-9*h)//2 + 1, (9*h)//2 + 1):
            coeffs = rows[h][mode % (9*h)]
            if not coeffs:
                continue
            gaussian = exponent(mode*mode, 18*h)
            wall = {j - gaussian: c for j, c in coeffs.items()}
            result.setdefault(Fraction(mode, h), []).append((h, mode, wall))
    return [result[s] for s in sorted(result, reverse=True)]


def flow_step(series, hamiltonian, a, height, bounds):
    """Apply one ordered Hamiltonian exponential to a pole numerator."""
    current = series
    accumulated = {key: value.copy() for key, value in series.items()}
    for iteration in range(1, height + 1):
        nxt = {}
        for (j, p), coeffs in current.items():
            for h, mode, wall in hamiltonian:
                level, output_mode = j + h, p - mode
                if level > height:
                    continue
                multiplier = Fraction(h*p + mode*(j-a), iteration)
                if not multiplier:
                    continue
                target = nxt.setdefault((level, output_mode), {})
                add_product(target, coeffs, wall, multiplier, bounds[level])
        current = {}
        for key, poly in nxt.items():
            if poly:
                assert abs(key[1]) <= MODE_BOUND, f"mode bound exceeded at {key}"
                current[key] = poly
                add_shift(accumulated.setdefault(key, {}), poly, 0, 1, bounds[key[0]])
        if not current:
            break
    return {key: value for key, value in accumulated.items() if value}


def wall_product(series, ordered_walls, a, height, bounds):
    for wall in ordered_walls:
        series = flow_step(series, wall, a, height, bounds)
    return series


def by_degree(series, degree):
    return {p: poly for (j, p), poly in series.items() if j == degree}


def pole_representative(a, residue, ordered_walls, bounds):
    boundary = theta(9*a, residue, bounds[0])
    representative = {(0, p): q for p, q in boundary.items()}
    deck = dict(representative)
    for j in range(1, a + 1):
        defect = by_degree(wall_product(deck, ordered_walls, a, j, bounds), j)
        correction = solve_deck(defect, 9*(a-j), bounds[j])
        for p in correction.keys() | defect.keys():
            polynomial = correction.get(p, {})
            lifted = polynomial.copy()
            add_shift(lifted, defect.get(p, {}), 0, -1, bounds[j])
            if polynomial:
                representative[j, p] = polynomial
            if lifted:
                deck[j, p] = lifted
    return representative, deck


def obstruction(m, f, g, deck_f, ordered_walls, bounds, upper):
    discrepancy = wall_product(deck_f, ordered_walls, 1, m, bounds)
    for key, poly in f.items():
        add_shift(discrepancy.setdefault(key, {}), poly, 0, -1, bounds[key[0]])
    result = {}
    for (j, p), coeffs in discrepancy.items():
        partner = g.get((m - j, -p))
        if partner:
            add_product(result, coeffs, partner, -1, upper)
    return result


def solve_row_system(rows, m, upper):
    wall_order = rays(rows, m)
    bounds = [upper + exponent(1, 9) + exponent(9*(m-j), 8) for j in range(m + 1)]
    lower = -exponent(9*m, 8) - exponent(1, 9)

    @lru_cache(maxsize=None)
    def polar(a, i):
        return pole_representative(a, i, wall_order, bounds)

    rhs = [{} for _ in range(9*m)]
    transitions = [[] for _ in range(9*m)]
    b = m-1
    for p in range(9*m):
        r = p//m + 1
        t = p-r
        delta = m*r-p
        normalizing = exponent(delta*delta, 18*m*b)
        f, deck = polar(1, r % 9)
        g, _ = polar(b, t % (9*b))
        raw = obstruction(m, f, g, deck, wall_order, bounds, upper + normalizing)
        add_shift(rhs[p], raw, -normalizing, Fraction(1, delta), upper)
        assert all(j >= lower for j in rhs[p])
        for sign in (-1, 1):
            h = sign
            while True:
                coefficient = delta + 9*b*h
                shift = exponent(coefficient*coefficient, 18*m*b) - normalizing
                assert shift > 0
                if shift > upper - lower:
                    break
                column = (p+9*h) % (9*m)
                transitions[column].append((p, shift, Fraction(-coefficient, delta)))
                h += sign

    queue, pending, result = [], {}, [{} for _ in range(9*m)]

    def insert(n, p, value):
        if not value or n > upper:
            return
        if n not in pending:
            pending[n] = {}
            heappush(queue, n)
        add(pending[n], p, value)

    for p, poly in enumerate(rhs):
        for degree, value in poly.items():
            insert(degree, p, value)
    while queue:
        n = heappop(queue)
        for p, value in pending.pop(n).items():
            result[p][n] = value
            for row, shift, scalar in transitions[p]:
                insert(n+shift, row, scalar*value)
    assert all(n >= 0 for row in result for n in row), f"negative coefficient at height {m}"
    return result


def read_fraction_row(text):
    return tuple(Fraction(x) for x in text.split())


EXPECTED = {
    (2, 0): ("0", "-1/4 3/2 3 4 9/2 6 6"),
    (2, 1): ("3/4", "1 3 3 6 3 9 4"),
    (3, 0): ("0", "1/9 -1 3 17 41 78 120"),
    (3, 1): ("5/3", "3 15 36 69 114 165 246"),
    (4, 0): ("0", "-1/16 3/4 -27/8 11/2 183/2 693/2 1829/2"),
    (4, 1): ("21/8", "13 90 315 806 1716 3195 5502"),
    (4, 2): ("3/2", "-1/4 9 297/4 275 2901/4 1575 5953/2"),
    (5, 0): ("0", "1/25 -3/5 18/5 -49/5 21/5 2547/5 13919/5"),
    (5, 1): ("18/5", "68 600 2712 8726 22746 51147 103429"),
    (5, 2): ("12/5", "1 57 498 2302 7557 20031 45678"),
}


def main():
    rows = {1: [{0: 1} if p % 3 == 0 else {} for p in range(9)]}
    for m in range(2, 6):
        rows[m] = solve_row_system(rows, m, exponent(10 + 6*(5-m)))
        for p in range(9*m):
            row = rows[m][p]
            assert row == rows[m][(p+3*m) % (9*m)] == rows[m][-p % (9*m)]
            assert not row or p % 3 == 0
        for (height, k), (start, values) in EXPECTED.items():
            if height != m:
                continue
            row = rows[m][3*k]
            lead = Fraction(start) * UNIT
            assert min(row) == lead, (m, k, Fraction(min(row), UNIT), start)
            got = tuple(row.get(lead + j*UNIT, 0) for j in range(7))
            want = read_fraction_row(values)
            assert got == want, (m, k, got, want)
            print(f"height {m}, k={k}: q^{start}, " + " ".join(map(str, got)), flush=True)


if __name__ == "__main__":
    main()

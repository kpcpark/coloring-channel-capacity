"""Pure-stdlib Zero-Float mathematical primitives for Extremal Capacity of Coloring Channels.

Implements exact ``fractions.Fraction`` signature polynomials, general-t partition
functions, uniform sunflower and Appendix D local-criterion kernels, uniform-path
recurrences, exact Sturm root counting, and sparse 9-variable polynomial arithmetic
for independent verification of the t = 4 Regime-2 exact algebraic certificate.
Zero external dependencies, zero float literals, zero true-division '/' operators.
"""

from __future__ import annotations

from fractions import Fraction
from typing import TypeAlias

MPoly: TypeAlias = dict[tuple[int, ...], Fraction]
UPoly: TypeAlias = list[Fraction]


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact Zero-Float rational division a / b without invoking Python's '/' operator."""
    if b == 0:
        raise ZeroDivisionError("Rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def frac_str(val: Fraction) -> str:
    """Deterministic exact string representation of a Fraction ('p/q' or 'p')."""
    return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"


def frac_pow_neg(base: Fraction, exp: int) -> Fraction:
    """Exact Zero-Float computation of base ** (-exp) for integer exp >= 0."""
    if exp < 0:
        raise ValueError("exp must be nonnegative")
    return frac_div(Fraction(1), base ** exp)


def nonempty_subsets(t: int) -> tuple[int, ...]:
    """Return bitmasks of all nonempty subsets of {0, ..., t - 1}."""
    return tuple(range(1, 1 << t))


def non_sun_sigs(t: int) -> tuple[int, ...]:
    """Return bitmasks of non-sunflower shared signatures {J | 2 <= |J| <= t - 1}."""
    return tuple(mask for mask in range(1, 1 << t) if 2 <= mask.bit_count() < t)


def is_valid_weight_profile(t: int, c: Fraction, weights: dict[int, Fraction]) -> bool:
    """Check RealWeightProfile.Valid: w_0 = 0, w_J >= 0, and sum_{j in J} w_J = c."""
    if weights.get(0, Fraction(0)) != 0:
        return False
    full_mask = (1 << t) - 1
    if any(mask < 0 or mask > full_mask or val < 0 for mask, val in weights.items()):
        return False
    for j in range(t):
        bit = 1 << j
        if sum((val for mask, val in weights.items() if mask & bit), Fraction(0)) != c:
            return False
    return True


def is_uniform_sunflower_weight(
    t: int, c: Fraction, weights: dict[int, Fraction], x: Fraction
) -> bool:
    """Check whether weights represent the uniform sunflower of core x."""
    full_mask = (1 << t) - 1
    if weights.get(full_mask, Fraction(0)) != x:
        return False
    if any(weights.get(1 << j, Fraction(0)) != c - x for j in range(t)):
        return False
    return all(
        val == 0 for mask, val in weights.items() if mask != full_mask and mask.bit_count() != 1
    )


def enumerate_int_weight_profiles(t: int, c: int) -> list[dict[int, int]]:
    """Exhaustively enumerate all valid integer WeightProfile t c as bitmask dicts."""
    shared = [m for m in range(1, 1 << t) if m.bit_count() >= 2]
    results: list[dict[int, int]] = []

    def _backtrack(idx: int, rem: tuple[int, ...], cur: dict[int, int]) -> None:
        if idx == len(shared):
            prof = dict(cur)
            for j in range(t):
                if rem[j]:
                    prof[1 << j] = rem[j]
            results.append(prof)
            return
        mask = shared[idx]
        max_v = min(rem[j] for j in range(t) if mask & (1 << j))
        for val in range(max_v + 1):
            if val:
                cur[mask] = val
            nxt = tuple(rem[j] - (val if (mask & (1 << j)) else 0) for j in range(t))
            _backtrack(idx + 1, nxt, cur)
            if val:
                del cur[mask]

    _backtrack(0, tuple(c for _ in range(t)), {})
    return results


def sig_poly_on(weights: dict[int, Fraction], u_mask: int, z: Fraction) -> Fraction:
    """Exact restricted signature polynomial P_U^w(z) via exact disjoint-cover DP."""
    nonzero = tuple((m, w) for m, w in weights.items() if m and (m & u_mask) == m and w != 0)
    memo: dict[int, Fraction] = {0: Fraction(1)}

    def _solve(mask: int) -> Fraction:
        cached = memo.get(mask)
        if cached is not None:
            return cached
        low_bit = mask & -mask
        total = _solve(mask ^ low_bit)
        for sig, w_val in nonzero:
            if (sig & low_bit) and (sig & mask) == sig:
                total = total - w_val * z * _solve(mask ^ sig)
        memo[mask] = total
        return total

    return _solve(u_mask)


def sig_poly(t: int, weights: dict[int, Fraction], z: Fraction) -> Fraction:
    """Exact full signature polynomial P_w(z) = P_{[t]}^w(z) (Lemma V.3)."""
    return sig_poly_on(weights, (1 << t) - 1, z)


def disjoint_partition(sigs: tuple[int, ...], y_map: dict[int, Fraction]) -> Fraction:
    """Exact general-t partition function Z(T, y) = sum_{F subset T disj} prod (-y_J)."""
    n = len(sigs)

    def _rec(idx: int, used_mask: int, prod: Fraction) -> Fraction:
        if idx == n:
            return prod
        total = _rec(idx + 1, used_mask, prod)
        sig = sigs[idx]
        if (used_mask & sig) == 0:
            y_val = y_map.get(sig, Fraction(0))
            if y_val != 0:
                total = total + _rec(idx + 1, used_mask | sig, prod * (-y_val))
        return total

    return _rec(0, 0, Fraction(1))


def sunflower_poly(t: int, c: Fraction, x: Fraction, z: Fraction) -> Fraction:
    """Exact uniform sunflower polynomial P_sun(t, c; x; z) = (1 - (c - x) z)^t - x z."""
    return (Fraction(1) - (c - x) * z) ** t - x * z


def f_b(t: int, b: int, u: Fraction, zeta: Fraction) -> Fraction:
    """Exact Appendix D local-criterion kernel F_b(u, zeta) (Lemma D.2)."""
    num = Fraction(t, b) * u * zeta
    den = (Fraction(1) - (Fraction(1) - u) * zeta) ** b
    return frac_div(num, den)


def m_b(t: int, b: int, zeta: Fraction) -> Fraction:
    """Exact closed-form maximum M_b(t, zeta) = max_{u in [0, 1]} F_b(u, zeta) (Lemma D.2)."""
    if b <= 1:
        return frac_div(Fraction(t) * zeta, Fraction(1) - zeta)
    if Fraction(b) * zeta <= Fraction(1):
        return frac_div(Fraction(t) * zeta, Fraction(b))
    base = frac_div(Fraction(b - 1), Fraction(b) * (Fraction(1) - zeta))
    return Fraction(t, b * b) * (base ** (b - 1))


def path_poly(c: Fraction, x: Fraction, z: Fraction, k: int) -> Fraction:
    """Exact path polynomial recurrence D_k(z) (Proposition VI.4)."""
    if k == 0:
        return Fraction(1)
    lin = Fraction(1) - (c - Fraction(2) * x) * z
    if k == 1:
        return lin
    prev, curr = Fraction(1), lin
    for _ in range(2, k + 1):
        prev, curr = curr, lin * curr - x * z * prev
    return curr


def cycle_poly(t: int, c: Fraction, x: Fraction, z: Fraction) -> Fraction:
    """Exact cycle polynomial P_cyc(t, c; x; z) = D_t(z) - x z D_{t-2}(z)."""
    return path_poly(c, x, z, t) - x * z * path_poly(c, x, z, t - 2)


def uniform_path_poly(t: int, c: Fraction, x: Fraction, z: Fraction) -> Fraction:
    """Exact uniform path polynomial D_t(z) - 2 x z D_{t-1}(z) + (x z)^2 D_{t-2}(z)."""
    xz = x * z
    return (
        path_poly(c, x, z, t)
        - Fraction(2) * xz * path_poly(c, x, z, t - 1)
        + xz * xz * path_poly(c, x, z, t - 2)
    )


def _upoly_trim(poly: UPoly) -> UPoly:
    out = list(poly)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def upoly_add(a: UPoly, b: UPoly, scale: Fraction = Fraction(1)) -> UPoly:
    """Exact univariate Fraction polynomial sum a + scale * b."""
    n = max(len(a), len(b))
    res = [
        (a[i] if i < len(a) else Fraction(0)) + scale * (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _upoly_trim(res)


def upoly_mul(a: UPoly, b: UPoly) -> UPoly:
    """Exact univariate Fraction polynomial product a * b."""
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai != 0:
            for j, bj in enumerate(b):
                if bj != 0:
                    res[i + j] = res[i + j] + ai * bj
    return _upoly_trim(res)


def upoly_eval(poly: UPoly, z: Fraction) -> Fraction:
    """Horner evaluation of univariate Fraction polynomial at z."""
    acc = Fraction(0)
    for coeff in reversed(poly):
        acc = acc * z + coeff
    return acc


def upoly_deriv(poly: UPoly) -> UPoly:
    """Exact formal derivative of univariate Fraction polynomial."""
    if len(poly) <= 1:
        return [Fraction(0)]
    return _upoly_trim([poly[i] * Fraction(i) for i in range(1, len(poly))])


def upoly_divmod(a: UPoly, b: UPoly) -> tuple[UPoly, UPoly]:
    """Exact Euclidean division of univariate Fraction polynomials a = q*b + r."""
    rem, div = _upoly_trim(a), _upoly_trim(b)
    if len(div) == 1 and div[0] == 0:
        raise ZeroDivisionError("Polynomial division by zero")
    deg_d, lead_d = len(div) - 1, div[-1]
    if len(rem) - 1 < deg_d:
        return [Fraction(0)], rem
    quot = [Fraction(0)] * (len(rem) - deg_d)
    while len(rem) - 1 >= deg_d and not (len(rem) == 1 and rem[0] == 0):
        shift = len(rem) - 1 - deg_d
        factor = frac_div(rem[-1], lead_d)
        quot[shift] = factor
        for i, dc in enumerate(div):
            rem[shift + i] = rem[shift + i] - factor * dc
        rem = _upoly_trim(rem)
    return _upoly_trim(quot), rem


def upoly_gcd(a: UPoly, b: UPoly) -> UPoly:
    """Exact monic GCD of two univariate Fraction polynomials."""
    x, y = _upoly_trim(a), _upoly_trim(b)
    while not (len(y) == 1 and y[0] == 0):
        _, rem = upoly_divmod(x, y)
        x, y = y, rem
    lead = x[-1]
    return [Fraction(0)] if lead == 0 else [frac_div(c, lead) for c in x]


def sturm_root_count(poly: UPoly, lo: Fraction, hi: Fraction) -> int:
    """Exact number of distinct real roots of poly in half-open interval (lo, hi]."""
    p = _upoly_trim(poly)
    if len(p) <= 1:
        return 0
    g = upoly_gcd(p, upoly_deriv(p))
    sf, _ = upoly_divmod(p, g)
    seq: list[UPoly] = [sf, upoly_deriv(sf)]
    while len(seq[-1]) > 1:
        _, rem = upoly_divmod(seq[-2], seq[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        seq.append([-c for c in rem])

    def _sign_changes(pt: Fraction) -> int:
        signs = [1 if v > 0 else -1 for s in seq if (v := upoly_eval(s, pt)) != 0]
        return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])

    return _sign_changes(lo) - _sign_changes(hi)


def path_upoly(c: Fraction, x: Fraction, k: int) -> UPoly:
    """Exact univariate polynomial D_k(z) in z."""
    lin = _upoly_trim([Fraction(1), -(c - Fraction(2) * x)])
    if k == 0:
        return [Fraction(1)]
    if k == 1:
        return lin
    prev, curr, xz = [Fraction(1)], lin, [Fraction(0), x]
    for _ in range(2, k + 1):
        prev, curr = curr, upoly_add(upoly_mul(lin, curr), upoly_mul(xz, prev), Fraction(-1))
    return curr


def cycle_upoly(t: int, c: Fraction, x: Fraction) -> UPoly:
    """Exact univariate cycle polynomial P_cyc(t, c; x; z) in z."""
    return upoly_add(
        path_upoly(c, x, t),
        upoly_mul([Fraction(0), x], path_upoly(c, x, t - 2)),
        Fraction(-1),
    )


def uniform_path_upoly(t: int, c: Fraction, x: Fraction) -> UPoly:
    """Exact univariate uniform path polynomial P_unip(t, c; x; z) in z."""
    p_t = path_upoly(c, x, t)
    p_1 = upoly_mul([Fraction(0), Fraction(2) * x], path_upoly(c, x, t - 1))
    p_2 = upoly_mul([Fraction(0), Fraction(0), x * x], path_upoly(c, x, t - 2))
    return upoly_add(upoly_add(p_t, p_1, Fraction(-1)), p_2)


def mpoly_add(a: MPoly, b: MPoly, scale: Fraction = Fraction(1)) -> MPoly:
    """Exact sparse multivariate Fraction polynomial sum a + scale * b."""
    out = dict(a)
    for mon, val in b.items():
        nxt = out.get(mon, Fraction(0)) + scale * val
        if nxt != 0:
            out[mon] = nxt
        else:
            out.pop(mon, None)
    return out


def mpoly_scale(a: MPoly, scale: Fraction) -> MPoly:
    """Exact scalar multiple scale * a of a sparse multivariate polynomial."""
    return {} if scale == 0 else {mon: val * scale for mon, val in a.items()}


def mpoly_mul(a: MPoly, b: MPoly) -> MPoly:
    """Exact sparse multivariate Fraction polynomial product a * b."""
    out: MPoly = {}
    for m1, v1 in a.items():
        for m2, v2 in b.items():
            mon = tuple(sorted(m1 + m2))
            nxt = out.get(mon, Fraction(0)) + v1 * v2
            if nxt != 0:
                out[mon] = nxt
            else:
                out.pop(mon, None)
    return out


def _lin_comb(pairs: tuple[tuple[MPoly, Fraction], ...]) -> MPoly:
    acc: MPoly = {}
    for poly, coeff in pairs:
        acc = mpoly_add(acc, poly, coeff)
    return acc


def build_regime2_lb_free(z: Fraction) -> tuple[MPoly, list[MPoly], list[MPoly]]:
    """Construct exact 9-variable lb_free(u; z), 16-term sq_basis, and 19 Handelman forms."""
    one: MPoly = {(): Fraction(1)}
    u: list[MPoly] = [{(i,): Fraction(1)} for i in range(9)]
    neg1, half = Fraction(-1), Fraction(1, 2)
    p_forms = [
        _lin_comb(
            ((one, Fraction(1)), (u[j], neg1), (u[8], neg1))
            + tuple((u[4 + k], neg1) for k in range(4) if k != j)
        )
        for j in range(4)
    ]
    q = [mpoly_add(one, p_forms[j], -z) for j in range(4)]
    d_forms = [
        _lin_comb(((u[j], neg1),) + tuple((u[k], Fraction(1)) for k in range(4) if k != j))
        for j in range(4)
    ]
    h0 = mpoly_add({(): half}, p_forms[0], neg1)
    s_sum = _lin_comb(tuple((u[j], half) for j in range(4)))
    q01, q02, q03 = mpoly_mul(q[0], q[1]), mpoly_mul(q[0], q[2]), mpoly_mul(q[0], q[3])
    q12, q13, q23 = mpoly_mul(q[1], q[2]), mpoly_mul(q[1], q[3]), mpoly_mul(q[2], q[3])
    a1, a2, a3 = mpoly_add(q23, q01), mpoly_add(q13, q02), mpoly_add(q12, q03)
    b1, b2, b3 = mpoly_add(q23, q01, neg1), mpoly_add(q13, q02, neg1), mpoly_add(q12, q03, neg1)
    a_bar = mpoly_scale(mpoly_add(mpoly_add(a1, a2), a3), Fraction(1, 3))
    del1 = _lin_comb(((u[0], half), (u[1], half), (u[2], -half), (u[3], -half)))
    del2 = _lin_comb(((u[0], half), (u[2], half), (u[1], -half), (u[3], -half)))
    del3 = _lin_comb(((u[0], half), (u[3], half), (u[1], -half), (u[2], -half)))

    lb = mpoly_mul(q01, q23)
    lb = mpoly_add(lb, mpoly_mul(s_sum, s_sum), z * z * Fraction(1, 12))
    lb = mpoly_add(lb, mpoly_mul(a_bar, s_sum), -z * half)
    for am in (a1, a2, a3):
        diff = mpoly_add(am, a_bar, neg1)
        lb = mpoly_add(lb, mpoly_mul(diff, diff), Fraction(-1, 4))
    for dm, bm in ((del1, b1), (del2, b2), (del3, b3)):
        lb = mpoly_add(lb, mpoly_mul(dm, dm), -z * z * Fraction(1, 4))
        lb = mpoly_add(lb, mpoly_mul(bm, dm), -z * half)
    for k in range(4):
        lb = mpoly_add(lb, mpoly_mul(u[4 + k], q[k]), -z)
    lb = mpoly_add(lb, u[8], -z)

    sq_basis = [one, *u, q01, q02, q03, q12, q13, q23]
    handelman_forms = [one, *u, *p_forms, *d_forms, h0]
    return lb, sq_basis, handelman_forms


def eval_horner_handelman(
    forms: list[MPoly], terms: list[tuple[list[int], int]], den_h: int
) -> MPoly:
    """Evaluate sum c_{a,b,c,d} L_a L_b L_c L_d via 4-level Horner nesting in exact Fraction."""
    tree: dict[int, dict[int, dict[int, list[tuple[int, int]]]]] = {}
    for idxs, num in terms:
        a, b, c, d = idxs
        tree.setdefault(a, {}).setdefault(b, {}).setdefault(c, []).append((d, num))
    total: MPoly = {}
    scale = Fraction(1, den_h)
    for a, b_map in tree.items():
        acc_b: MPoly = {}
        for b, c_map in b_map.items():
            acc_c: MPoly = {}
            for c, d_list in c_map.items():
                acc_d: MPoly = {}
                for d, num in d_list:
                    acc_d = mpoly_add(acc_d, forms[d], Fraction(num))
                acc_c = mpoly_add(acc_c, mpoly_mul(forms[c], acc_d))
            acc_b = mpoly_add(acc_b, mpoly_mul(forms[b], acc_c))
        total = mpoly_add(total, mpoly_mul(forms[a], acc_b), scale)
    return total

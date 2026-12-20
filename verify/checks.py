"""Pure-stdlib Zero-Float mathematical verification suites for Coloring Channels.

Independently verifies all four headline theorems (Main Theorems 1, 2A/2B/2C, 3, 4A/4B)
and constructive non-vacuity witnesses NV1-NV5 using exact ``fractions.Fraction``
arithmetic (zero float literals, zero numeric true-division '/', max_abs_error = "0").
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

if __package__:
    from .primitives import (
        build_regime2_lb_free,
        cycle_poly,
        cycle_upoly,
        disjoint_partition,
        enumerate_int_weight_profiles,
        eval_horner_handelman,
        f_b,
        frac_div,
        frac_pow_neg,
        frac_str,
        is_uniform_sunflower_weight,
        is_valid_weight_profile,
        m_b,
        mpoly_add,
        mpoly_mul,
        non_sun_sigs,
        nonempty_subsets,
        path_poly,
        path_upoly,
        sig_poly,
        sig_poly_on,
        sturm_root_count,
        sunflower_poly,
        uniform_path_poly,
        uniform_path_upoly,
        upoly_add,
        upoly_eval,
        upoly_mul,
    )
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from primitives import (  # type: ignore[import-not-found,no-redef]
        build_regime2_lb_free,
        cycle_poly,
        cycle_upoly,
        disjoint_partition,
        enumerate_int_weight_profiles,
        eval_horner_handelman,
        f_b,
        frac_div,
        frac_pow_neg,
        frac_str,
        is_uniform_sunflower_weight,
        is_valid_weight_profile,
        m_b,
        mpoly_add,
        mpoly_mul,
        non_sun_sigs,
        nonempty_subsets,
        path_poly,
        path_upoly,
        sig_poly,
        sig_poly_on,
        sturm_root_count,
        sunflower_poly,
        uniform_path_poly,
        uniform_path_upoly,
        upoly_add,
        upoly_eval,
        upoly_mul,
    )

VERIFY_DIR = Path(__file__).resolve().parent
REGIME2_CERT_PATH = VERIFY_DIR.joinpath("regime2_cert.json")
REGIME2_CERT_SHA256 = "7fa727b5a166175a00d8124af6d1a5c9635824bfc3e86d76afca02150c779b89"
REGIME2_CERT_BYTES = 47_938
Z_HI_T4 = Fraction(267, 500)


def check_t4_and_regime2_cert(cert_path: Path = REGIME2_CERT_PATH) -> dict[str, Any]:
    """Verify Main Theorem 1 & NV1: t=4 c=2 exhaustive, c=3..25 threshold, Regime 1 & Regime 2 cert."""
    profiles_42 = enumerate_int_weight_profiles(4, 2)
    assert len(profiles_42) == 139
    z7, sun_count, max_edge_y = Fraction(7, 25), 0, Fraction(0)
    ns_vals: list[Fraction] = []
    for prof_int in profiles_42:
        w = {m: Fraction(v) for m, v in prof_int.items()}
        assert is_valid_weight_profile(4, Fraction(2), w)
        if any(is_uniform_sunflower_weight(4, Fraction(2), w, Fraction(x)) for x in range(3)):
            sun_count += 1
            continue
        ns_vals.append(sig_poly(4, w, z7))
        for m, v in w.items():
            if m.bit_count() == 2 and v > 0:
                b0, b1 = (j for j in range(4) if m & (1 << j))
                den = (Fraction(1) - w.get(1 << b0, Fraction(0)) * z7) * (
                    Fraction(1) - w.get(1 << b1, Fraction(0)) * z7
                )
                max_edge_y = max(max_edge_y, frac_div(v * z7, den))
    min_ns = min(ns_vals)
    assert sun_count == 3 and len(ns_vals) == 136
    assert min_ns == Fraction(414, 15625) and min_ns * (25 ** 4) == Fraction(10350)
    assert max_edge_y <= Fraction(14, 25)
    p_sun_42 = sunflower_poly(4, Fraction(2), Fraction(1), z7)
    assert p_sun_42 == Fraction(-4399, 390625) and p_sun_42 < 0

    c_witnesses: dict[int, int] = {}
    for c in range(3, 26):
        z_c = frac_div(Z_HI_T4, Fraction(c))
        x_hit = next(
            (x for x in range(1, c) if sunflower_poly(4, Fraction(c), Fraction(x), z_c) < 0), None
        )
        assert x_hit is not None, f"No core x < c with P_sun(4,{c},x,267/(500*{c})) < 0"
        c_witnesses[c] = x_hit
    z_nv1 = Fraction(267, 5500)
    nv1_sun_val = sunflower_poly(4, Fraction(11), Fraction(3), z_nv1)
    assert nv1_sun_val < 0
    w_nv1_ns: dict[int, Fraction] = {
        1: Fraction(8), 2: Fraction(8), 4: Fraction(8), 8: Fraction(8),
        14: Fraction(1), 13: Fraction(1), 11: Fraction(1), 7: Fraction(1),
    }
    assert is_valid_weight_profile(4, Fraction(11), w_nv1_ns)
    nv1_ns_val = sig_poly(4, w_nv1_ns, z_nv1)
    assert nv1_ns_val > 0

    edge_bound = frac_div(Fraction(1), Fraction(4) * (Fraction(1) - Z_HI_T4))
    f2_half = f_b(4, 2, Fraction(1, 2), Z_HI_T4)
    m3_val = m_b(4, 3, Z_HI_T4)
    assert edge_bound == Fraction(125, 233) < Fraction(1)
    assert f2_half == Fraction(534000, 537289) < Fraction(1)
    assert m3_val == Fraction(4000000, 4397409) < Fraction(1)
    for num_u in range(0, 11):
        u_pt = Fraction(num_u, 20)
        assert f_b(4, 2, u_pt, Z_HI_T4) <= f2_half and f_b(4, 3, u_pt, Z_HI_T4) <= m3_val

    raw = cert_path.read_bytes()
    cert_sha = hashlib.sha256(raw).hexdigest()
    assert len(raw) == REGIME2_CERT_BYTES and cert_sha == REGIME2_CERT_SHA256
    cert = json.loads(raw.decode("utf-8"))
    assert cert["schema"] == "t4_regime2_exact_cert_v2"
    assert Fraction(cert["z_num"], cert["z_den"]) == Z_HI_T4
    assert cert["n_squares"] == len(cert["sq_vecs_int"]) == 4
    assert cert["n_handelman"] == len(cert["handelman_terms"]) == 715
    assert cert["n_pos_rem"] == len(cert["pos_rem"]) == 323
    assert cert["n_neg_rem"] == len(cert["neg_rem"]) == 380

    lb_free, sq_basis, hand_forms = build_regime2_lb_free(Z_HI_T4)
    den_sq = Fraction(1, cert["den_sq"])
    sos: dict[tuple[int, ...], Fraction] = {}
    for vec in cert["sq_vecs_int"]:
        assert len(vec) == 16
        lin: dict[tuple[int, ...], Fraction] = {}
        for coeff, bpoly in zip(vec, sq_basis):
            if coeff:
                lin = mpoly_add(lin, bpoly, Fraction(coeff) * den_sq)
        sos = mpoly_add(sos, mpoly_mul(lin, lin))
    for idxs, num in cert["handelman_terms"]:
        assert len(idxs) == 4 and num > 0 and all(0 <= idx <= 18 for idx in idxs)
    hand = eval_horner_handelman(hand_forms, cert["handelman_terms"], cert["den_h"])

    rem = mpoly_add(mpoly_add(lb_free, sos, Fraction(-1)), hand, Fraction(-1))
    cert_margin = Fraction(int(cert["net_margin_num"]), int(cert["net_margin_den"]))
    rhs_rem: dict[tuple[int, ...], Fraction] = {(): cert_margin}
    for mon, n_s, d_s in cert["pos_rem"]:
        assert len(mon) >= 1 and all(0 <= v <= 8 for v in mon)
        c_f = Fraction(int(n_s), int(d_s))
        assert c_f > 0
        rhs_rem = mpoly_add(rhs_rem, {tuple(mon): c_f})
    for mon, n_s, d_s in cert["neg_rem"]:
        assert len(mon) >= 1 and all(0 <= v <= 8 for v in mon)
        c_f = Fraction(int(n_s), int(d_s))
        assert c_f > 0
        rhs_rem = mpoly_add(rhs_rem, {(): c_f, tuple(mon): -c_f})

    diff = mpoly_add(rem, rhs_rem, Fraction(-1))
    assert len(diff) == 0
    net_from_rem = rem.get((), Fraction(0)) - sum(
        (-v for k, v in rem.items() if k and v < 0), Fraction(0)
    )
    assert net_from_rem == cert_margin == Fraction(20338712632371, 15625000000000000)
    assert Fraction(13016, 10000000) < net_from_rem < Fraction(1302, 1000000)
    return {
        "passed": True,
        "max_abs_error": "0",
        "t4_c2_total_profiles": len(profiles_42),
        "t4_c2_sunflowers": sun_count,
        "t4_c2_non_sunflowers": len(ns_vals),
        "t4_c2_min_non_sun_scaled_25_4": 10350,
        "t4_c2_p_sun_7_25": frac_str(p_sun_42),
        "t4_c3_to_25_verified": len(c_witnesses),
        "nv1_c11_x3_sun_poly_267_5500": frac_str(nv1_sun_val),
        "nv1_c11_non_sun_poly_267_5500": frac_str(nv1_ns_val),
        "regime1_edge_bound": frac_str(edge_bound),
        "regime1_f2_half": frac_str(f2_half),
        "regime1_m3": frac_str(m3_val),
        "regime2_cert_sha16": cert_sha[:16],
        "regime2_monomial_diff_count": len(diff),
        "regime2_rem_nonconst_terms": sum(1 for k in rem if k),
        "regime2_net_margin": frac_str(net_from_rem),
    }


def check_telescoping_and_kappa() -> dict[str, Any]:
    """Verify Main Theorems 2A, 2B, 2C & NV2: (k-1) telescoping, M_b, 1.461/1.473/1.542 & t=55."""
    w_nv2: dict[int, Fraction] = {1: Fraction(2), 2: Fraction(2), 4: Fraction(2), 7: Fraction(1)}
    assert is_valid_weight_profile(3, Fraction(3), w_nv2)
    small_nv2 = {m: v for m, v in w_nv2.items() if m.bit_count() <= 1}
    nv2_p_val = sig_poly_on(small_nv2, 7, Fraction(1, 6))
    assert nv2_p_val == Fraction(8, 27) and nv2_p_val > 0

    telescoping_checks = 0
    profiles: tuple[tuple[int, Fraction, dict[int, Fraction]], ...] = (
        (3, Fraction(3), w_nv2),
        (
            3,
            Fraction(3),
            {1: Fraction(1), 2: Fraction(1), 4: Fraction(1), 3: Fraction(1), 5: Fraction(1), 6: Fraction(1)},
        ),
        (
            4,
            Fraction(4),
            {1: Fraction(2), 2: Fraction(2), 4: Fraction(2), 8: Fraction(2),
             3: Fraction(1), 12: Fraction(1), 15: Fraction(1)},
        ),
        (
            4,
            Fraction(3),
            {1: Fraction(1), 2: Fraction(1), 4: Fraction(1), 8: Fraction(1),
             14: Fraction(1), 7: Fraction(1), 9: Fraction(1)},
        ),
    )
    for t_val, c_val, w_prof in profiles:
        assert is_valid_weight_profile(t_val, c_val, w_prof)
        for k in range(1, t_val):
            small_w = {m: v for m, v in w_prof.items() if m.bit_count() <= k}
            for zeta in (Fraction(1, 4), Fraction(1, 3), Fraction(1, 2)):
                z_pt = frac_div(zeta, c_val) * ((Fraction(1) - zeta) ** (k - 1))
                assert frac_pow_neg(Fraction(1) - zeta, k - 1) < frac_pow_neg(Fraction(1) - zeta, k)
                for u_mask in nonempty_subsets(t_val):
                    p_u = sig_poly_on(small_w, u_mask, z_pt)
                    assert p_u > 0
                    for j in range(t_val):
                        bit = 1 << j
                        if u_mask & bit:
                            p_er = sig_poly_on(small_w, u_mask ^ bit, z_pt)
                            assert p_er > 0
                            s_j = sum((v for m, v in small_w.items() if m & bit), Fraction(0))
                            lhs = Fraction(1) - frac_div(s_j, c_val) * zeta
                            assert lhs <= frac_div(p_u, p_er)
                            telescoping_checks += 1

    fb_mb_checks = 0
    for t_val in (4, 10, 55):
        for b_val in (2, 3, 4, 5):
            for zeta in (Fraction(1, 5), Fraction(1, 3), Fraction(2, 5), Z_HI_T4):
                mb_val = m_b(t_val, b_val, zeta)
                for num_u in range(0, 11):
                    assert f_b(t_val, b_val, Fraction(num_u, 10), zeta) <= mb_val
                    fb_mb_checks += 1
                if Fraction(b_val) * zeta > Fraction(1):
                    u_star = frac_div(Fraction(1) - zeta, Fraction(b_val - 1) * zeta)
                    assert Fraction(0) < u_star < Fraction(1)
                    assert f_b(t_val, b_val, u_star, zeta) == mb_val
                else:
                    assert f_b(t_val, b_val, Fraction(1), zeta) == mb_val

    real_specs = (
        (5, Fraction(7477, 5000), 1),
        (10, Fraction(3229, 2500), 2),
        (11, Fraction(1271, 1000), 2),
        (25, Fraction(2859, 2500), 2),
    )
    cap_real, cap_c3, cap_c2 = Fraction(1461, 1000), Fraction(1473, 1000), Fraction(1542, 1000)
    for t_val, u_hi, k in real_specs:
        assert (u_hi ** (t_val - 1)) > Fraction(t_val)
        z_hi = Fraction(1) - frac_div(Fraction(t_val - 1), Fraction(t_val) * u_hi)
        assert frac_pow_neg(Fraction(1) - z_hi, k - 1) <= cap_real and m_b(t_val, k + 1, z_hi) <= cap_real

    int_c3_specs = (
        (5, Fraction(4663, 10000), 1),
        (10, Fraction(1531, 5000), 2),
        (20, Fraction(77, 400), 2),
        (55, Fraction(921, 10000), 3),
    )
    for t_val, z_hi, k in int_c3_specs:
        assert sunflower_poly(t_val, Fraction(3), Fraction(1), frac_div(z_hi, Fraction(3))) < 0
        assert frac_pow_neg(Fraction(1) - z_hi, k - 1) <= cap_c3 and m_b(t_val, k + 1, z_hi) <= cap_c3

    int_c2_specs = (
        (5, Fraction(4903, 10000), 1),
        (10, Fraction(3299, 10000), 2),
        (50, Fraction(1121, 10000), 3),
        (115, Fraction(601, 10000), 5),
    )
    for t_val, z_hi, k in int_c2_specs:
        assert sunflower_poly(t_val, Fraction(2), Fraction(1), frac_div(z_hi, Fraction(2))) < 0
        assert frac_pow_neg(Fraction(1) - z_hi, k - 1) <= cap_c2 and m_b(t_val, k + 1, z_hi) <= cap_c2

    fact, e_taylor_upper = 1, Fraction(1)
    for m in range(1, 9):
        fact *= m
        e_taylor_upper = e_taylor_upper + Fraction(1, fact)
    e_hi = Fraction(193, 71)
    assert e_taylor_upper + Fraction(1, 8 * fact) < e_hi and (e_hi ** 4) < Fraction(55)
    z_55_tail = Fraction(6, 55)
    assert sunflower_poly(55, Fraction(3), Fraction(1), Fraction(2, 55)) < 0
    eps_55_k4 = frac_pow_neg(Fraction(1) - z_55_tail, 3)
    m5_55 = m_b(55, 5, z_55_tail)
    assert eps_55_k4 == Fraction(166375, 117649) <= cap_c3 and m5_55 == Fraction(6, 5) <= cap_c3
    return {
        "passed": True,
        "max_abs_error": "0",
        "telescoping_ratio_checks": telescoping_checks,
        "fb_mb_checks": fb_mb_checks,
        "nv2_t3_c3_sig_poly_1_6": frac_str(nv2_p_val),
        "nv2_t55_c3_zeta_hi": frac_str(z_55_tail),
        "nv2_t55_c3_k4_eps": frac_str(eps_55_k4),
        "nv2_t55_c3_m5": frac_str(m5_55),
        "real_1461_witnesses": len(real_specs),
        "int_c3_1473_witnesses": len(int_c3_specs),
        "int_c2_1542_witnesses": len(int_c2_specs),
    }


def check_uniform_paths_spectral() -> dict[str, Any]:
    """Verify Main Theorem 3 & NV3: recurrences, exact t=3 c=2 x=1 equality & t=4 c=5 x=1 sandwich."""
    recurrence_checks = 0
    rec_cases = (
        (3, Fraction(2), Fraction(1)),
        (4, Fraction(5), Fraction(1)),
        (5, Fraction(6), Fraction(2)),
    )
    for t_val, c_val, x_val in rec_cases:
        pu = path_upoly(c_val, x_val, t_val)
        cu = cycle_upoly(t_val, c_val, x_val)
        uu = uniform_path_upoly(t_val, c_val, x_val)
        for z_pt in (Fraction(0), Fraction(1, 10), Fraction(1, 5)):
            assert path_poly(c_val, x_val, z_pt, t_val) == upoly_eval(pu, z_pt)
            assert cycle_poly(t_val, c_val, x_val, z_pt) == upoly_eval(cu, z_pt)
            assert uniform_path_poly(t_val, c_val, x_val, z_pt) == upoly_eval(uu, z_pt)
            recurrence_checks += 1

    z_third = Fraction(1, 3)
    assert uniform_path_poly(3, Fraction(2), Fraction(1), z_third) == Fraction(0)
    assert cycle_poly(3, Fraction(2), Fraction(1), z_third) == Fraction(0)
    assert path_poly(Fraction(2), Fraction(1), z_third, 3) == Fraction(1, 3)
    u321 = uniform_path_upoly(3, Fraction(2), Fraction(1))
    c321 = cycle_upoly(3, Fraction(2), Fraction(1))
    p321 = path_upoly(Fraction(2), Fraction(1), 3)
    assert u321 == [Fraction(1), Fraction(-4), Fraction(3)]
    assert c321 == [Fraction(1), Fraction(-3)] and p321 == [Fraction(1), Fraction(-2)]
    assert sturm_root_count(u321, Fraction(0), Fraction(1, 4)) == 0
    assert sturm_root_count(u321, Fraction(0), z_third) == 1
    assert sturm_root_count(c321, Fraction(0), z_third) == 1

    cos7_poly = [Fraction(1), Fraction(-4), Fraction(-4), Fraction(8)]
    c7_lo, c7_hi = Fraction(9009, 10000), Fraction(9010, 10000)
    assert upoly_eval(cos7_poly, c7_lo) < 0 < upoly_eval(cos7_poly, c7_hi)
    assert sturm_root_count(cos7_poly, c7_lo, c7_hi) == 1
    assert sturm_root_count(cos7_poly, c7_hi, Fraction(1)) == 0
    s_lo, s_hi = Fraction(19523, 10000), Fraction(19524, 10000)
    assert s_lo * s_lo < Fraction(3) + c7_lo * c7_lo and Fraction(3) + c7_hi * c7_hi < s_hi * s_hi
    psi_lo, psi_hi = (c7_lo + s_lo) ** 2, (c7_hi + s_hi) ** 2
    z_psi_lo, z_psi_hi = frac_div(Fraction(1), psi_hi), frac_div(Fraction(1), psi_lo)

    p451 = path_upoly(Fraction(5), Fraction(1), 4)
    c451 = cycle_upoly(4, Fraction(5), Fraction(1))
    u451 = uniform_path_upoly(4, Fraction(5), Fraction(1))
    z_sep_up, z_hi_path = Fraction(13, 100), Fraction(7, 50)
    assert sturm_root_count(c451, Fraction(0), z_psi_lo) == 1 and upoly_eval(c451, z_psi_lo) < 0
    assert sturm_root_count(u451, Fraction(0), z_psi_hi) == 0
    assert upoly_eval(u451, z_psi_hi) > 0 > upoly_eval(u451, z_sep_up)
    assert sturm_root_count(u451, z_psi_hi, z_sep_up) == 1
    assert sturm_root_count(p451, Fraction(0), z_sep_up) == 0
    assert upoly_eval(p451, z_sep_up) > 0 > upoly_eval(p451, z_hi_path)
    assert sturm_root_count(p451, z_sep_up, z_hi_path) == 1

    extra_cases = (
        (4, Fraction(4), Fraction(1), Fraction(15, 100), Fraction(16, 100)),
        (5, Fraction(5), Fraction(1), Fraction(12, 100), Fraction(125, 1000)),
        (5, Fraction(6), Fraction(2), Fraction(95, 1000), Fraction(1, 10)),
        (6, Fraction(5), Fraction(1), Fraction(118, 1000), Fraction(122, 1000)),
    )
    for t_val, c_val, x_val, z_lo, z_hi in extra_cases:
        c_p = cycle_upoly(t_val, c_val, x_val)
        u_p = uniform_path_upoly(t_val, c_val, x_val)
        p_p = path_upoly(c_val, x_val, t_val)
        assert sturm_root_count(c_p, Fraction(0), z_lo) == 1
        assert sturm_root_count(u_p, Fraction(0), z_lo) == 0
        assert sturm_root_count(u_p, z_lo, z_hi) == 1
        assert sturm_root_count(p_p, Fraction(0), z_hi) == 0
    return {
        "passed": True,
        "max_abs_error": "0",
        "recurrence_checks": recurrence_checks,
        "nv3_t3_c2_x1_exact_theta": "3",
        "nv3_t4_c5_x1_psi_lo": frac_str(psi_lo),
        "nv3_t4_c5_x1_psi_hi": frac_str(psi_hi),
        "nv3_t4_c5_x1_z_sep": frac_str(z_sep_up),
        "extra_sturm_ordered_cases": len(extra_cases),
    }


def check_local_opt_and_blocks() -> dict[str, Any]:
    """Verify Main Theorems 4A, 4B & NV4, NV5: t^(k-1)<k^(t-1), local perturbations, Lem VII.5, Case 2."""
    exp_pairs = 0
    for t_val in range(3, 13):
        for k_val in range(2, t_val):
            assert (t_val ** (k_val - 1)) < (k_val ** (t_val - 1))
            exp_pairs += 1
    assert exp_pairs == 55 and (5 ** 2) == 25 < 81 == (3 ** 4)

    u_lo, u_hi = Fraction(149534, 100000), Fraction(149536, 100000)
    assert (u_lo ** 4) < Fraction(5) < (u_hi ** 4)
    z_lo = Fraction(1) - frac_div(Fraction(4), Fraction(5) * u_lo)
    z_hi = Fraction(1) - frac_div(Fraction(4), Fraction(5) * u_hi)
    x_lo = frac_div(Fraction(1), Fraction(5) * u_hi - Fraction(4))
    x_hi = frac_div(Fraction(1), Fraction(5) * u_lo - Fraction(4))
    x_mid = (x_lo + x_hi) * Fraction(1, 2)
    assert z_lo < z_hi and Fraction(9, 25) > Fraction(1, 5)
    p_dx_pos = sunflower_poly(5, Fraction(1), x_mid + Fraction(1, 100), z_hi)
    p_dx_neg = sunflower_poly(5, Fraction(1), x_mid - Fraction(1, 100), z_hi)
    assert p_dx_pos > 0 and p_dx_neg > 0

    eps = Fraction(1, 1000)
    p_in, p_out = Fraction(1) - x_mid - eps, Fraction(1) - x_mid
    w_nv4: dict[int, Fraction] = {
        1: p_in, 2: p_in, 4: p_in, 8: p_out, 16: p_out, 7: eps, 31: x_mid,
    }
    assert is_valid_weight_profile(5, Fraction(1), w_nv4) and len(non_sun_sigs(5)) == 25
    nv4_ns_val = sig_poly(5, w_nv4, z_hi)
    assert nv4_ns_val > 0
    q_in_u, q_out_u = [Fraction(1), -p_in], [Fraction(1), -p_out]
    q_out_sq = upoly_mul(q_out_u, q_out_u)
    q_in_cb = upoly_mul(upoly_mul(q_in_u, q_in_u), q_in_u)
    p_nv4_u = upoly_add(
        upoly_add(upoly_mul(q_in_cb, q_out_sq), upoly_mul([Fraction(0), eps], q_out_sq), Fraction(-1)),
        [Fraction(0), x_mid],
        Fraction(-1),
    )
    assert upoly_eval(p_nv4_u, z_hi) == nv4_ns_val
    assert sturm_root_count(p_nv4_u, Fraction(0), z_hi) == 0

    lem75_cases = (
        ((3, 5, 6), {3: Fraction(1, 5), 5: Fraction(1, 4), 6: Fraction(3, 10)}),
        ((3, 12, 5, 10), {3: Fraction(1, 4), 12: Fraction(1, 4), 5: Fraction(1, 5), 10: Fraction(1, 5)}),
        (
            (3, 6, 12, 9, 14),
            {3: Fraction(1, 6), 6: Fraction(1, 6), 12: Fraction(1, 6), 9: Fraction(1, 6), 14: Fraction(1, 6)},
        ),
    )
    for sigs, y_map in lem75_cases:
        y_sum = sum((y_map[s] for s in sigs), Fraction(0))
        assert y_sum <= Fraction(1)
        z_part = disjoint_partition(sigs, y_map)
        assert Fraction(1) - y_sum <= z_part <= Fraction(1)

    z_44 = Fraction(267, 2000)
    assert sunflower_poly(4, Fraction(4), Fraction(1), z_44) < 0
    w_nv5: dict[int, Fraction] = {
        1: Fraction(1), 2: Fraction(1), 4: Fraction(1), 8: Fraction(1),
        14: Fraction(1), 13: Fraction(1), 11: Fraction(1), 7: Fraction(1),
    }
    assert is_valid_weight_profile(4, Fraction(4), w_nv5)
    nv5_p_val = sig_poly(4, w_nv5, z_44)
    assert nv5_p_val == Fraction(1616368817521, 16000000000000) and nv5_p_val > 0
    q_1 = [Fraction(1), Fraction(-1)]
    q_1_4 = upoly_mul(upoly_mul(q_1, q_1), upoly_mul(q_1, q_1))
    p_nv5_u = upoly_add(q_1_4, upoly_mul([Fraction(0), Fraction(4)], q_1), Fraction(-1))
    assert upoly_eval(p_nv5_u, z_44) == nv5_p_val
    assert sturm_root_count(p_nv5_u, Fraction(0), z_44) == 0

    case2_specs = (
        (3, 2, Fraction(31, 50)),
        (4, 3, Z_HI_T4),
        (5, 3, Fraction(471, 1000)),
        (6, 3, Fraction(423, 1000)),
        (7, 3, Fraction(48, 125)),
        (8, 3, Fraction(353, 1000)),
        (10, 4, Fraction(307, 1000)),
        (11, 4, Fraction(36, 125)),
        (12, 4, Fraction(34, 125)),
        (13, 4, Fraction(129, 500)),
    )
    max_case2_mb = Fraction(0)
    for t_val, b0, z_hat in case2_specs:
        assert sunflower_poly(t_val, Fraction(3), Fraction(1), frac_div(z_hat, Fraction(3))) < 0
        assert Fraction(b0) * z_hat > Fraction(1)
        mb_val = m_b(t_val, b0, z_hat)
        assert mb_val < Fraction(1)
        max_case2_mb = max(max_case2_mb, mb_val)
    z_t9 = Fraction(41, 125)
    assert sunflower_poly(9, Fraction(3), Fraction(1), frac_div(z_t9, Fraction(3))) < 0
    assert Fraction(3) * z_t9 <= Fraction(1) and m_b(9, 3, z_t9) < Fraction(1)
    return {
        "passed": True,
        "max_abs_error": "0",
        "exp_ineq_pairs": exp_pairs,
        "nv4_t5_c1_dx_pos": frac_str(p_dx_pos),
        "nv4_t5_c1_dx_neg": frac_str(p_dx_neg),
        "nv4_t5_c1_non_sun_poly": frac_str(nv4_ns_val),
        "lemma_vii_5_checks": len(lem75_cases),
        "nv5_t4_c4_non_sun_poly": frac_str(nv5_p_val),
        "case2_small_t_count": len(case2_specs),
        "case2_max_m_b0": frac_str(max_case2_mb),
    }

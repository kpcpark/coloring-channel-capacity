"""Standalone pure-stdlib Zero-Float exact verifier for Extremal Capacity of Coloring Channels.

Independently verifies all four headline theorems (Main Theorems 1, 2A/2B/2C, 3, 4A/4B),
the exact 9-variable t = 4 Regime-2 SOS/Handelman polynomial certificate (715 terms,
4 squares, NET_MARGIN = 20338712632371/15625000000000000 > 0), and all five constructive
non-vacuity witnesses (NV1-NV5) matching ColoringChannels/Statement.lean using 100% Python
3.10+ standard library only under exact rational arithmetic (fractions.Fraction and
arbitrary-precision integers; zero float literals, zero numeric '/' operators,
max_abs_error = "0").
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any

if __package__:
    from .checks import (
        check_local_opt_and_blocks,
        check_t4_and_regime2_cert,
        check_telescoping_and_kappa,
        check_uniform_paths_spectral,
    )
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from checks import (  # type: ignore[import-not-found,no-redef]
        check_local_opt_and_blocks,
        check_t4_and_regime2_cert,
        check_telescoping_and_kappa,
        check_uniform_paths_spectral,
    )

OPEN_BOUNDARIES: tuple[str, ...] = (
    "Conjecture VII.14 for t >= 5, c >= 3 (specifically t = 5, c >= 5 and t >= 6, c >= 3): "
    "exact equality Theta(t, c) = Theta_sun(t, c) remains open beyond our asymptotic and local theorems.",
    "Continuous t = 4 real-core relaxation Theta^R(4) = Theta_sun^R(4) at the irrational "
    "real-core threshold zeta_4^* = 1 - 3 * 4^(-4/3) ~= 0.52753 "
    "(Main Theorem 1 resolves all discrete integer c >= 2 via zeta_4^* <= zeta_int(4, c) < 267/500 for c >= 3).",
    "Section VIII Open Problems #3 (1/poly(q) approximation hardness of C(q, I)) and #4 "
    "(explicit capacity-achieving coloring-channel codes).",
    "MainTheorem4B degenerate boundary corner (|J*| = b_sun = t * zeta_int(t, c) in N with zero "
    "private weights p_j = 0 on J*) under the 3-disjunct strict non-sunflower criterion.",
)


def run_all_checks() -> dict[str, Any]:
    """Execute all four exact Zero-Float verification suites and return a float-free report."""
    t0_ns = time.perf_counter_ns()
    thm1 = check_t4_and_regime2_cert()
    thm2 = check_telescoping_and_kappa()
    thm3 = check_uniform_paths_spectral()
    thm4 = check_local_opt_and_blocks()
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    all_ok = all(bool(sec.get("passed")) for sec in (thm1, thm2, thm3, thm4))
    return {
        "status": "PASS" if all_ok else "FAIL",
        "passed": all_ok,
        "max_abs_error": "0",
        "dependencies": "pure-stdlib",
        "suites_passed": 4 if all_ok else 0,
        "suites_total": 4,
        "wall_time_ms": elapsed_ms,
        "open_boundaries": list(OPEN_BOUNDARIES),
        "results": {
            "main_thm1_t4_and_regime2_cert": thm1,
            "main_thm2_telescoping_and_kappa": thm2,
            "main_thm3_uniform_paths_spectral": thm3,
            "main_thm4_local_opt_and_blocks": thm4,
        },
    }


def main() -> int:
    report = run_all_checks()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

"""Pytest suite for standalone pure-stdlib Zero-Float verifier (verify/)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tokenize
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from checks import (  # noqa: E402
    REGIME2_CERT_BYTES,
    REGIME2_CERT_SHA256,
    Z_HI_T4,
)
from primitives import (  # noqa: E402
    cycle_upoly,
    disjoint_partition,
    enumerate_int_weight_profiles,
    f_b,
    frac_div,
    m_b,
    sig_poly,
    sturm_root_count,
    sunflower_poly,
    uniform_path_upoly,
)
from verify_coloring_channels import OPEN_BOUNDARIES, run_all_checks  # noqa: E402

ALLOWED_STDLIB_IMPORTS = frozenset(
    {
        "__future__",
        "ast",
        "fractions",
        "hashlib",
        "json",
        "pathlib",
        "subprocess",
        "sys",
        "time",
        "tokenize",
        "typing",
    }
)
LOCAL_MODULES = frozenset({"primitives", "checks", "verify_coloring_channels"})


def _assert_no_floats(obj: Any, path: str = "$") -> None:
    assert type(obj).__name__ not in {"float", "complex"}, f"Float detected at {path}: {obj!r}"
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_floats(v, f"{path}[{idx}]")


@pytest.fixture(scope="module")
def full_report() -> dict[str, Any]:
    return run_all_checks()


def test_01_pure_stdlib_zero_float_ast_hygiene() -> None:
    """Confirm every verify/*.py file uses pure stdlib, zero floats, and zero numeric true-division."""
    py_files = sorted(VERIFY_DIR.glob("*.py"))
    assert len(py_files) == 4
    for fp in py_files:
        src = fp.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(fp))
        imports: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imports.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                imports.add(node.module.split(".")[0])
            elif isinstance(node, ast.Constant):
                assert type(node.value).__name__ not in {"float", "complex"}, (
                    f"{fp.name}:L{node.lineno} float literal"
                )
            elif isinstance(node, ast.Name):
                assert node.id not in {"float", "complex", "round"}, (
                    f"{fp.name}:L{node.lineno} {node.id}"
                )
            elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                raise AssertionError(f"{fp.name}:L{node.lineno} true-division '/' forbidden")
            elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                raise AssertionError(f"{fp.name}:L{node.lineno} '/=' forbidden")
        allowed = ALLOWED_STDLIB_IMPORTS | LOCAL_MODULES | (
            {"pytest"} if fp.name == "test_verify.py" else set()
        )
        assert imports.issubset(allowed), f"{fp.name} unexpected imports: {sorted(imports - allowed)}"
        with fp.open("rb") as fh:
            for tok in tokenize.tokenize(fh.readline):
                if tok.type == tokenize.NUMBER:
                    assert "." not in tok.string and "e" not in tok.string.lower(), (
                        f"{fp.name}:L{tok.start[0]} non-integer numeric token {tok.string!r}"
                    )


def test_02_main_theorem_1_and_regime2_cert(full_report: dict[str, Any]) -> None:
    """Verify (4, 2) exhaustive 139 profiles, c=3..25, Regime 1 bounds, and Regime 2 exact cert."""
    res = full_report["results"]["main_thm1_t4_and_regime2_cert"]
    assert res["passed"] is True
    assert res["t4_c2_total_profiles"] == 139
    assert res["t4_c2_sunflowers"] == 3
    assert res["t4_c2_non_sunflowers"] == 136
    assert res["t4_c2_min_non_sun_scaled_25_4"] == 10350
    assert res["nv1_c11_x3_sun_poly_267_5500"] == "-81301457531/14297851562500"
    assert res["nv1_c11_non_sun_poly_267_5500"] == "75712241086/3574462890625"
    assert res["regime1_edge_bound"] == "125/233"
    assert res["regime1_f2_half"] == "534000/537289"
    assert res["regime1_m3"] == "4000000/4397409"
    assert res["regime2_monomial_diff_count"] == 0
    assert res["regime2_net_margin"] == "20338712632371/15625000000000000"
    assert res["regime2_cert_sha16"] == REGIME2_CERT_SHA256[:16]
    cert_file = VERIFY_DIR.joinpath("regime2_cert.json")
    assert cert_file.stat().st_size == REGIME2_CERT_BYTES
    assert len(enumerate_int_weight_profiles(4, 2)) == 139
    assert f_b(4, 2, Fraction(1, 2), Z_HI_T4) == Fraction(534000, 537289)
    assert m_b(4, 3, Z_HI_T4) == Fraction(4000000, 4397409)


def test_03_main_theorem_2_telescoping_and_kappa(full_report: dict[str, Any]) -> None:
    """Verify (k - 1) coloring-telescoping checks, M_b, NV2, and 1.461 / 1.473 / 1.542 bounds."""
    res = full_report["results"]["main_thm2_telescoping_and_kappa"]
    assert res["passed"] is True
    assert res["telescoping_ratio_checks"] > 200
    assert res["nv2_t3_c3_sig_poly_1_6"] == "8/27"
    assert res["nv2_t55_c3_zeta_hi"] == "6/55"
    assert res["nv2_t55_c3_k4_eps"] == "166375/117649"
    assert res["nv2_t55_c3_m5"] == "6/5"
    assert sunflower_poly(55, Fraction(3), Fraction(1), Fraction(2, 55)) < 0


def test_04_main_theorem_3_uniform_paths_spectral(full_report: dict[str, Any]) -> None:
    """Verify uniform path recurrences, exact t=3 c=2 x=1 equality, and Sturm sandwiches."""
    res = full_report["results"]["main_thm3_uniform_paths_spectral"]
    assert res["passed"] is True
    assert res["nv3_t3_c2_x1_exact_theta"] == "3"
    assert res["extra_sturm_ordered_cases"] == 4
    u321 = uniform_path_upoly(3, Fraction(2), Fraction(1))
    c321 = cycle_upoly(3, Fraction(2), Fraction(1))
    assert sturm_root_count(u321, Fraction(0), Fraction(1, 3)) == 1
    assert sturm_root_count(c321, Fraction(0), Fraction(1, 3)) == 1


def test_05_main_theorem_4_local_opt_and_blocks(full_report: dict[str, Any]) -> None:
    """Verify t^(k-1) < k^(t-1), NV4, Lemma VII.5, NV5, and all 10 Case-2 small-t bounds."""
    res = full_report["results"]["main_thm4_local_opt_and_blocks"]
    assert res["passed"] is True
    assert res["exp_ineq_pairs"] == 55
    assert res["nv5_t4_c4_non_sun_poly"] == "1616368817521/16000000000000"
    assert res["case2_small_t_count"] == 10
    assert res["case2_max_m_b0"] == "75/76"
    z_part = disjoint_partition((3, 5, 6), {3: Fraction(1, 5), 5: Fraction(1, 4), 6: Fraction(3, 10)})
    assert Fraction(1, 4) <= z_part <= Fraction(1)
    w_nv5 = {
        1: Fraction(1), 2: Fraction(1), 4: Fraction(1), 8: Fraction(1),
        14: Fraction(1), 13: Fraction(1), 11: Fraction(1), 7: Fraction(1),
    }
    assert sig_poly(4, w_nv5, Fraction(267, 2000)) == Fraction(1616368817521, 16000000000000)


def test_06_open_boundaries_and_zero_float_report(full_report: dict[str, Any]) -> None:
    """Verify exact 4 open boundaries, max_abs_error == '0', and float-free report."""
    assert full_report["status"] == "PASS"
    assert full_report["passed"] is True
    assert full_report["max_abs_error"] == "0"
    assert full_report["dependencies"] == "pure-stdlib"
    assert full_report["suites_passed"] == 4
    assert len(OPEN_BOUNDARIES) == 4
    assert full_report["open_boundaries"] == list(OPEN_BOUNDARIES)
    _assert_no_floats(full_report)


def test_07_cli_subprocess_json_float_free() -> None:
    """Run verify_coloring_channels.py as a standalone CLI and confirm exit 0 and float-free JSON."""
    proc = subprocess.run(
        [sys.executable, str(VERIFY_DIR.joinpath("verify_coloring_channels.py"))],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    payload = json.loads(proc.stdout)
    assert payload["status"] == "PASS"
    assert payload["passed"] is True
    assert payload["max_abs_error"] == "0"
    assert payload["suites_passed"] == 4
    _assert_no_floats(payload)

"""Hostile & negative-control test suite for vmf-on-sharp-lsi."""
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_zero_float as vzf


def test_v01_zero_float_ast_passes():
    assert vzf.ast_audit_zero_float(ROOT / "scripts/verify_zero_float.py") == (0, 0, 0)


def test_v01_negative_control_rejects_float_injection(tmp_path):
    bad = tmp_path / "bad.py"
    bad.write_text("x = 3.14159\n", encoding="utf-8")
    lits, calls, imps = vzf.ast_audit_zero_float(bad)
    assert lits == 1 and calls == 0 and imps == 0


def test_v02_machin_pi_bracket():
    lo, ub = vzf.verify_machin_pi()
    assert lo == Fraction(6283, 2000)
    assert ub == Fraction(3927, 1250)


def test_v03_n2_certificates_pass():
    info = vzf.verify_n2_circle_certificates()
    assert info["origin_lb"] == Fraction(625, 1254)
    assert info["R_corner"] == Fraction(1250, 627)
    assert info["y_corner"] == Fraction(522144, 1161875)
    assert info["exp_y_ub"] < info["R_corner"]


def test_v03_negative_control_rejects_overclaimed_c():
    # Claiming c = 55/100 (c^2 = 0.3025) at k0 = 69/100 MUST fail Holley-Stroock / corner check!
    with pytest.raises(AssertionError):
        vzf.verify_n2_circle_certificates(c=Fraction(55, 100))


def test_v03_negative_control_rejects_overclaimed_dawson_u0():
    # True Dawson peak u_0 ~ 1.306936 < 131/100, so u0 = 131/100 MUST fail!
    with pytest.raises(AssertionError):
        vzf.verify_n2_circle_certificates(u0=Fraction(131, 100))


def test_v03_negative_control_rejects_corrupted_pi():
    # Corrupted pi_ub = 7 MUST fail origin bound (119/50)/(2*7*(19/25)) = 85/380 < 1/4!
    with pytest.raises(AssertionError):
        vzf.verify_n2_circle_certificates(pi_ub=Fraction(7, 1))


def test_v04_riccati_and_identities():
    vzf.verify_riccati_and_algebraic_identities()


def test_v05_lattice_thresholds_and_negative_controls():
    vzf.verify_lattice_on_thresholds()
    # Negative controls: Langevin (N-2)/Delta does NOT strictly beat N/(2*Delta) for N <= 4
    assert not (2 * (4 - 2) > 4)
    assert not (2 * (3 - 2) > 3)
    # W_2/T_2 sqrt(N(N-2))/Delta does NOT beat N/(2*Delta) at N = 2
    assert not (4 * 2 * (2 - 2) > 2 * 2)


def test_standalone_cli_exit_zero():
    res = subprocess.run(
        [sys.executable, str(ROOT / "scripts/verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, res.stderr
    assert "ALL V01-V07 ZERO-FLOAT EXACT-Q/Z CHECKS PASSED 100%!" in res.stdout

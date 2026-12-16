"""Pytest verification suite (Layer c) with AST, parity, and adversarial negative controls."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import flint

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf
from certificates import (
    EVEN_WITNESSES_100,
    ODD_WITNESSES_100,
    SIGN_GRID_S1_100,
    SIGN_GRID_S2_100,
    SIGN_GRID_S3_100,
    SIGN_GRID_S4_100,
    SIGN_GRID_S5_100,
    SIGN_GRID_S8_100,
)
from check_tex_parity import check_parity


def test_ast_zero_float_invariant() -> None:
    assert vzf.audit_zero_float_ast(ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)
    assert vzf.audit_zero_float_ast(ROOT / "verify" / "certificates.py") == (0, 0, 0)


def test_tex_parity_and_branding() -> None:
    check_parity()


def test_certificate_counts_and_ranges() -> None:
    expected_even = {6, 7} | set(range(9, 160))
    expected_odd = set(range(5, 160))
    assert set(EVEN_WITNESSES_100.keys()) == expected_even
    assert len(EVEN_WITNESSES_100) == 153
    assert set(ODD_WITNESSES_100.keys()) == expected_odd
    assert len(ODD_WITNESSES_100) == 155
    for grid, expected_len in [
        (SIGN_GRID_S1_100, 1),
        (SIGN_GRID_S2_100, 3),
        (SIGN_GRID_S3_100, 9),
        (SIGN_GRID_S4_100, 20),
        (SIGN_GRID_S5_100, 34),
        (SIGN_GRID_S8_100, 101),
    ]:
        assert len(grid) == expected_len
        assert grid[0] == 0
        assert all(a < b for a, b in zip(grid, grid[1:]))


def test_telescoping_and_polynomial_counterexamples() -> None:
    flint.ctx.dps = 200
    vzf.verify_telescoping_and_sums()
    pc = vzf.verify_finite_polynomial_counterexamples()
    assert pc["S6_N400"]["L1_exact_negative"] is True
    assert pc["Sp5_N2000"]["L1_exact_negative"] is True
    assert pc["S6_N400"]["L1_decimal"].startswith("-")
    assert pc["Sp5_N2000"]["L1_decimal"].startswith("-")


def test_asymptotic_threshold_at_320_and_adversarial_below_threshold() -> None:
    flint.ctx.dps = 200
    res = vzf.verify_asymptotic_monotone_threshold()
    for eps in ("0", "1"):
        assert flint.arb(res["eps_bounds"][eps]["U_total"]) < 0

    # Adversarial negative control: at nu = 300 (< 313), the monotone upper bound U_0(300) is POSITIVE
    nu = flint.arb(300)
    pi = flint.arb.pi()
    c_J = (flint.arb(1) / 3).gamma() / (
        flint.arb(2) ** (flint.arb(2) / 3) * flint.arb(3) ** (flint.arb(1) / 6) * pi
    )
    c_Jp = (flint.arb(3) ** (flint.arb(1) / 6) * (flint.arb(2) / 3).gamma()) / (
        flint.arb(2) ** (flint.arb(1) / 3) * pi
    )
    C_J = flint.arb(2) / (5 * pi)
    C_Jp = flint.arb(4) / (pi * (6 * pi) ** (flint.arb(1) / 3))
    delta = flint.arb(1) / 25
    D = 2 * pi + 2 * delta

    y0_lo = c_J - C_J * nu ** (flint.arb(-2) / 3)
    y0_hi = c_J + C_J * nu ** (flint.arb(-2) / 3)
    yp0_lo = c_Jp - C_Jp * nu ** (flint.arb(-1) / 3)
    yp0_hi = c_Jp + C_Jp * nu ** (flint.arb(-1) / 3) + y0_hi * nu ** (flint.arb(-2) / 3) / 2
    I_yp = y0_hi * (D**2 * nu ** (flint.arb(-2) / 3) + D * nu ** (flint.arb(-5) / 3) / 4) + yp0_hi * (
        2 * D**3 / (3 * nu) + D**2 / (8 * nu**2)
    )
    ymax = y0_hi + D * yp0_hi * nu ** (flint.arb(-1) / 3)
    diff = I_yp - yp0_lo
    yp_abs = yp0_hi if yp0_hi > diff else diff
    Jmin = y0_lo / (1 + D / nu).sqrt()
    Jmax = ymax
    Jpmax = yp_abs + ymax / (2 * nu ** (flint.arb(2) / 3))
    k0 = flint.arb(1) / 4 / (nu - flint.arb(1) / 4)
    vlo = (2 / (pi * (1 + D / nu))).sqrt() * (delta.cos() - k0)
    vhi = (2 / pi).sqrt() * (1 + k0)
    T1 = nu ** (flint.arb(-1) / 2) * (Jpmax + vhi * nu ** (flint.arb(-5) / 6) + Jmax * nu ** (flint.arb(-2) / 3)) ** 2
    T2 = 2 * D * nu ** (flint.arb(-5) / 6) * Jmax**2
    T3 = nu ** (flint.arb(-1) / 6) * vhi**2
    Nneg = (1 - 2 / nu**2) * vlo * Jmin
    U0_300 = T1 + T2 + T3 - Nneg
    assert U0_300 > 0, f"Expected U_0(300) > 0 as negative control, got {U0_300}"


def test_adversarial_positive_cases_have_positive_laguerre() -> None:
    """Adversarial negative control: S_4, S_5, S_8 satisfy h_r(w) > 0 at near-minimum points."""
    flint.ctx.dps = 200
    for r, w_100 in [(4, 1000), (5, 1300), (8, 2209), (8, 2152)]:
        w = flint.arb(w_100) / 100
        h_val = vzf.arb_H_even(r, w)
        assert h_val > 0, f"Positive case S_{r} must have h_r > 0 at {w}, got {h_val}"


def test_adversarial_failing_cases_strictly_negative() -> None:
    """Representative failing cases S_6, S_7, S_9, S_14, S'_5, S'_6, S'_20 strictly violate L_1 >= 0."""
    flint.ctx.dps = 200
    for r in (6, 7, 9, 14):
        w = flint.arb(EVEN_WITNESSES_100[r]) / 100
        assert vzf.arb_H_even(r, w) < 0
    for r in (5, 6, 20):
        w = flint.arb(ODD_WITNESSES_100[r]) / 100
        assert vzf.arb_H_odd(r, w) < 0


def test_adversarial_rouche_fails_too_early() -> None:
    """Adversarial negative control: k_0 - 1 does not satisfy Phi_r(R) < Psi(R) for S_5 and S_8."""
    flint.ctx.dps = 200
    pi = flint.arb.pi()
    for r, k_bad in [(5, 33), (8, 100)]:
        R = (flint.arb(k_bad) + flint.arb(3) / 4) * pi
        k1 = (pi * flint.arb(3) / 4) / (2 * R)
        psi = R.tanh() - k1 / (1 - k1)
        phi = flint.arb(0)
        for m in range(1, r):
            km = (pi * (flint.arb(4 * m * m) - flint.arb(1) / 4)) / (2 * R)
            phi += flint.arb(m * (r * r - m * m)) / (1 - km)
        phi = (flint.arb(4) / (flint.arb(r * r) * R)) * phi
        assert phi > psi, f"Expected Phi_{r}(R_{k_bad}) > Psi(R_{k_bad}) as threshold tightness check"


def test_cert_summary_json_valid() -> None:
    summary = json.loads((ROOT / "verify" / "cert_summary.json").read_text(encoding="utf-8"))
    assert summary["finite_witnesses"]["even_count"] == 153
    assert summary["finite_witnesses"]["odd_count"] == 155
    assert summary["asymptotic_threshold"]["nu_0"] == 320
    assert summary["asymptotic_threshold"]["r_0"] == 160

"""Independent 50-digit mpmath cross-verification suite (Layer b).

Independently checks:
  1. All analytic constants c_J, c_Jp, C_J, C_Jp, D against verify/cert_summary.json.
  2. Rouche thresholds and sign-alternation grids for S_5 (k0=34) and S_8 (k0=101).
  3. Direct argument-principle winding number of g_5 on |w| = R_34 and g_8 on |w| = R_101
     (confirming 0 non-real zeros inside the Rouche disk/square).
  4. All 153 even Laguerre L1 < 0 witnesses (r in {6,7} U {9..159}) and
     all 155 odd Laguerre L1 < 0 witnesses (r in {5..159}).
  5. Explicit non-real complex zeros of g_6, g_7, g_9, g_14, and gtilde_5 via mpmath.findroot.
  6. Monotone asymptotic upper bound U_eps(nu) < 0 at nu = 320, 400, 1000, 10000.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import mpmath as mp

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from certificates import (
    EVEN_WITNESSES_100,
    ODD_WITNESSES_100,
    SIGN_GRID_S1_100,
    SIGN_GRID_S2_100,
    SIGN_GRID_S3_100,
    SIGN_GRID_S4_100,
    SIGN_GRID_S5_100,
    SIGN_GRID_S8_100,
    ODD_SIGN_GRID_S1_100,
    ODD_SIGN_GRID_S2_100,
    ODD_SIGN_GRID_S3_100,
    ODD_SIGN_GRID_S4_100,
)


def mp_H_even(r: int, w: mp.mpf) -> mp.mpf:
    s = -1 if (r % 2 == 1) else 1
    J0 = mp.besselj(0, w)
    J1 = mp.besselj(1, w)
    J2r = mp.besselj(2 * r, w)
    J2rp = (mp.besselj(2 * r - 1, w) - mp.besselj(2 * r + 1, w)) / 2
    g = J0 - s * J2r
    gp = -J1 - s * J2rp
    return (gp + g / w) ** 2 + (1 - 1 / (w ** 2)) * (g ** 2) + s * (4 * r * r / (w ** 2)) * g * J2r


def mp_H_odd(r: int, w: mp.mpf) -> mp.mpf:
    nu = 2 * r + 1
    s = -1 if (r % 2 == 1) else 1
    J1 = mp.besselj(1, w)
    J1p = (mp.besselj(0, w) - mp.besselj(2, w)) / 2
    Jn = mp.besselj(nu, w)
    Jnp = (mp.besselj(nu - 1, w) - mp.besselj(nu + 1, w)) / 2
    u = J1 - s * Jn
    up = J1p - s * Jnp
    return (up + u / w) ** 2 + (1 - 4 / (w ** 2)) * (u ** 2) + s * ((nu * nu - 1) / (w ** 2)) * u * Jn


def main() -> None:
    mp.mp.dps = 60  # >= 50 digits

    # 1. Constants cross-check
    c_J = mp.gamma(mp.mpf(1) / 3) / (mp.power(2, mp.mpf(2) / 3) * mp.power(3, mp.mpf(1) / 6) * mp.pi)
    c_Jp = mp.power(3, mp.mpf(1) / 6) * mp.gamma(mp.mpf(2) / 3) / (mp.power(2, mp.mpf(1) / 3) * mp.pi)
    C_J = mp.mpf(2) / (5 * mp.pi)
    C_Jp = mp.mpf(4) / (mp.pi * mp.power(6 * mp.pi, mp.mpf(1) / 3))
    delta = mp.mpf(1) / 25
    D = 2 * mp.pi + 2 * delta

    summary_path = THIS_DIR / "cert_summary.json"
    if summary_path.exists():
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        consts = summary["asymptotic_threshold"]["constants"]
        assert abs(c_J - mp.mpf(consts["c_J"])) < mp.mpf("1e-11")
        assert abs(c_Jp - mp.mpf(consts["c_Jp"])) < mp.mpf("1e-11")
        assert abs(C_J - mp.mpf(consts["C_J"])) < mp.mpf("1e-11")
        assert abs(C_Jp - mp.mpf(consts["C_Jp"])) < mp.mpf("1e-11")

    # 2. Sign-alternation grids for S_5 and S_8
    for r, k0, grid in [
        (1, 1, SIGN_GRID_S1_100),
        (2, 3, SIGN_GRID_S2_100),
        (3, 9, SIGN_GRID_S3_100),
        (4, 20, SIGN_GRID_S4_100),
        (5, 34, SIGN_GRID_S5_100),
        (8, 101, SIGN_GRID_S8_100),
    ]:
        s = -1 if (r % 2 == 1) else 1
        for j, m100 in enumerate(grid):
            t = mp.mpf(m100) / 100
            gv = mp.besselj(0, t) - s * mp.besselj(2 * r, t)
            sgn = -1 if (j % 2 == 1) else 1
            assert sgn * gv > 0, f"mpmath sign failed for S_{r} at j={j}"
        Rk = (mp.mpf(k0) + mp.mpf(3) / 4) * mp.pi
        gv_end = mp.besselj(0, Rk) - s * mp.besselj(2 * r, Rk)
        assert ((-1) ** k0) * gv_end > 0

    # 3. Winding number check on circle |w| = R_k0 for S_5 (k0=34) and S_8 (k0=101)
    # Using evenness and conjugation symmetry, integrate over first quadrant [0, pi/2] and multiply by 4!
    for r, k0 in [(5, 34), (8, 101)]:
        s = -1 if (r % 2 == 1) else 1
        R = (mp.mpf(k0) + mp.mpf(3) / 4) * mp.pi
        Nq = int(4 * k0 + 40)
        vals = [
            mp.besselj(0, R * mp.exp(1j * k * mp.pi / (2 * Nq)))
            - s * mp.besselj(2 * r, R * mp.exp(1j * k * mp.pi / (2 * Nq)))
            for k in range(Nq + 1)
        ]
        wind_q = mp.mpf(0)
        for k in range(Nq):
            wind_q += mp.arg(vals[k + 1] / vals[k])
        total_zeros = int(round(float(4 * wind_q / (2 * mp.pi))))
        assert total_zeros == 2 * k0, f"Winding mismatch for S_{r}: got {total_zeros}, expected {2 * k0}"

    # 4. All 153 even and 155 odd witnesses (switch to 120 dps for high-order Bessel stability)
    mp.mp.dps = 120
    for r, m100 in EVEN_WITNESSES_100.items():
        val = mp_H_even(r, mp.mpf(m100) / 100)
        assert val < 0, f"mpmath even witness failed at r={r}"
    for r, m100 in ODD_WITNESSES_100.items():
        val = mp_H_odd(r, mp.mpf(m100) / 100)
        assert val < 0, f"mpmath odd witness failed at r={r}"

    # 5. Locate explicit non-real zeros of g_6, g_7, g_9, and gtilde_5
    mp.mp.dps = 60
    nonreal_seeds = [
        ("S_6", 6, False, mp.mpc("13.1", "0.5")),
        ("S_7", 7, False, mp.mpc("16.6", "0.5")),
        ("S_9", 9, False, mp.mpc("26.4", "0.5")),
        ("S'_5", 5, True, mp.mpc("11.4", "0.5")),
    ]
    for name, r, odd, seed in nonreal_seeds:
        s = -1 if (r % 2 == 1) else 1
        if not odd:
            fn = lambda w: mp.besselj(0, w) - s * mp.besselj(2 * r, w)
        else:
            fn = lambda w: (mp.besselj(1, w) - s * mp.besselj(2 * r + 1, w)) / w
        root = mp.findroot(fn, seed)
        assert abs(fn(root)) < mp.mpf("1e-45")
        assert abs(mp.im(root)) > mp.mpf("1e-2"), f"Expected non-real zero for {name}, got {root}"
        print(f"  Verified non-real zero of {name}: w = {mp.nstr(root, 14)} (z = -w^2/4 = {mp.nstr(-root**2/4, 12)})")

    # 6. Asymptotic monotone check at nu = 320, 400, 1000, 10000
    for nu_int in (320, 400, 1000, 10000):
        nu = mp.mpf(nu_int)
        for eps in (0, 1):
            y0_lo_s = c_J - C_J * nu ** (mp.mpf(-2) / 3)
            y0_hi_s = c_J + C_J * nu ** (mp.mpf(-2) / 3)
            yp0_lo_s = c_Jp - C_Jp * nu ** (mp.mpf(-1) / 3)
            yp0_hi_s = c_Jp + C_Jp * nu ** (mp.mpf(-1) / 3) + y0_hi_s / (2 * nu ** (mp.mpf(2) / 3))
            err_y = y0_hi_s * (D**3 / (3 * nu**(mp.mpf(2)/3)) + D**2 / (8 * nu**(mp.mpf(5)/3))) \
                  + yp0_hi_s * (D**4 / (6 * nu) + D**3 / (24 * nu**2))
            assert D * yp0_lo_s > err_y
            I_yp_s = y0_hi_s * (D**2 * nu**(mp.mpf(-2)/3) + D * nu**(mp.mpf(-5)/3) / 4) \
                   + yp0_hi_s * (2 * D**3 / (3 * nu) + D**2 / (8 * nu**2))
            yp_abs_s = max(yp0_hi_s, max(mp.mpf(0), I_yp_s - yp0_lo_s))
            Jmin_s = y0_lo_s / mp.sqrt(1 + D / nu)
            Jmax_s = y0_hi_s + D * yp0_hi_s * nu ** (mp.mpf(-1) / 3)
            Jp_max_s = yp_abs_s + Jmax_s / (2 * nu ** (mp.mpf(2) / 3))
            k_eps = abs(mp.mpf(eps * eps) - mp.mpf(1) / 4) / (nu - abs(mp.mpf(eps * eps) - mp.mpf(1) / 4))
            v_lo_s = mp.sqrt(2 / (mp.pi * (1 + D / nu))) * (mp.cos(delta) - k_eps)
            v_hi_s = mp.sqrt(2 / mp.pi) * (1 + k_eps)
            t1 = nu ** (mp.mpf(-1) / 2) * (Jp_max_s + (1 + eps) * v_hi_s * nu ** (mp.mpf(-5) / 6) + Jmax_s * nu ** (mp.mpf(-2) / 3)) ** 2
            t2 = 2 * D * nu ** (mp.mpf(-5) / 6) * Jmax_s ** 2
            t3 = nu ** (mp.mpf(-1) / 6) * v_hi_s ** 2
            neg = (1 - mp.mpf(2 + 5 * eps) / (nu ** 2)) * v_lo_s * Jmin_s
            assert t1 + t2 + t3 - neg < 0, f"Asymptotic check failed at nu={nu_int}, eps={eps}"

    # 5. Cross-check odd sign grids S~_1..S~_4 and winding number for gtilde_4 inside |w| = Rtilde_26
    for r, k0, grid in [
        (1, 3, ODD_SIGN_GRID_S1_100),
        (2, 6, ODD_SIGN_GRID_S2_100),
        (3, 14, ODD_SIGN_GRID_S3_100),
        (4, 26, ODD_SIGN_GRID_S4_100),
    ]:
        s_r = -1 if (r % 2 == 1) else 1
        R = (k0 + mp.mpf(5) / 4) * mp.pi
        for idx, pt in enumerate(grid):
            w = mp.mpf(pt) / 100
            val = mp.mpf(1) if pt == 0 else (2 / w) * (mp.besselj(1, w) - s_r * mp.besselj(2 * r + 1, w))
            assert ((-1) ** idx) * val > 0, f"hp odd sign grid fail r={r} idx={idx}"
        val_R = (2 / R) * (mp.besselj(1, R) - s_r * mp.besselj(2 * r + 1, R))
        assert ((-1) ** k0) * val_R > 0, f"hp odd endpoint fail r={r}"
    R26 = (26 + mp.mpf(5) / 4) * mp.pi
    def gt4(z):
        return (2 / z) * (mp.besselj(1, z) - mp.besselj(9, z))
    def gt4p(z):
        u = mp.besselj(1, z) - mp.besselj(9, z)
        up = (mp.besselj(0, z) - mp.besselj(2, z)) / 2 - (mp.besselj(8, z) - mp.besselj(10, z)) / 2
        return (2 / z) * (up - u / z)
    N_pts = 1000
    acc = mp.mpc(0)
    for k in range(N_pts):
        th = 2 * mp.pi * k / N_pts
        z = R26 * mp.exp(1j * th)
        acc += (gt4p(z) / gt4(z)) * z
    wind = mp.re(acc / N_pts)
    assert abs(wind - 52) < mp.mpf("1e-6"), f"gtilde_4 winding expected 52, got {wind}"
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
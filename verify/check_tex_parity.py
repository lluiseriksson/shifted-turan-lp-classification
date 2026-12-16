"""Check digit-for-digit parity between paper/main.tex and verified certificates,
plus branding, dash, and Lean axiom-wording invariants."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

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


def check_parity() -> None:
    tex_path = ROOT / "paper" / "main.tex"
    summary_path = ROOT / "verify" / "cert_summary.json"
    audit_path = ROOT / "lean" / "AuditAxioms.lean"

    tex = tex_path.read_text(encoding="utf-8")
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    audit = audit_path.read_text(encoding="utf-8")

    # 1. Canonical author & zero accented i in author name
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical \\author{Lluis Eriksson}"
    assert "pdfauthor={Lluis Eriksson}" in tex, "Missing canonical pdfauthor"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, (
        "Accented author name detected in paper/main.tex"
    )

    # 2. Zero dashes (--, ---, en-dash, em-dash) in LaTeX source
    for bad in ["--", "---", "\u2013", "\u2014"]:
        assert bad not in tex, f"Disallowed dash token {bad!r} found in paper/main.tex"

    # 3. Never claim "axiom-free" or "no axioms"
    lower = tex.lower()
    assert "axiom-free" not in lower and "no axioms" not in lower, (
        "Forbidden axiom-free / no axioms phrasing found"
    )
    assert r"\{\texttt{propext}, \texttt{Quot.sound}\}" in tex, (
        "Missing exact Lean standard axioms specification"
    )

    # 4. Every analytic constant & asymptotic bound matches cert_summary.json digit-for-digit
    c = summary["asymptotic_threshold"]["constants"]
    for key in ["c_J", "c_Jp", "C_J", "C_Jp", "D"]:
        val = c[key]
        assert val in tex, f"Constant {key}={val} missing from paper/main.tex"

    for eps in ["0", "1"]:
        eb = summary["asymptotic_threshold"]["eps_bounds"][eps]
        for key in ["T1", "T2", "T3", "N_neg", "U_total"]:
            val = eb[key]
            assert val in tex, f"Asymptotic bound eps={eps} {key}={val} missing from paper/main.tex"
    assert summary["asymptotic_threshold"]["eps_bounds"]["0"]["first_exit_margin"] in tex

    # 5. Every Rouche table entry matches digit-for-digit
    rc = summary["positive_cases"]["rouche"]
    for r_str in ["1", "2", "3", "4", "5", "8"]:
        row = rc[r_str]
        for key in ["R_k0", "Phi_r", "Psi", "margin"]:
            assert row[key] in tex, f"Rouche r={r_str} {key}={row[key]} missing from paper/main.tex"

    # 6. Every sign-grid min_signed_interior and every grid integer present
    sgs = summary["positive_cases"]["sign_grids"]
    for r_str, grid in [
        ("1", SIGN_GRID_S1_100),
        ("2", SIGN_GRID_S2_100),
        ("3", SIGN_GRID_S3_100),
        ("4", SIGN_GRID_S4_100),
        ("5", SIGN_GRID_S5_100),
        ("8", SIGN_GRID_S8_100),
    ]:
        assert sgs[r_str]["min_signed_interior"] in tex, f"min_signed_interior for r={r_str} missing"
        for pt in grid:
            assert str(pt) in tex, f"Sign-grid point {pt} for r={r_str} missing from paper/main.tex"

    # 7. All 153 even and 155 odd witness pairs present verbatim in tables
    for r, m in EVEN_WITNESSES_100.items():
        token = f"{r} & {m}"
        assert token in tex, f"Even witness pair {token!r} missing from paper/main.tex"
    for r, m in ODD_WITNESSES_100.items():
        token = f"{r} & {m}"
        assert token in tex, f"Odd witness pair {token!r} missing from paper/main.tex"

    # 8. Worst finite witnesses & polynomial counterexamples
    fw = summary["finite_witnesses"]
    assert fw["even_worst"]["h_r"] in tex
    assert fw["odd_worst"]["htilde_r"] in tex
    pc = summary["polynomial_counterexamples"]
    assert pc["S6_N400"]["L1_decimal"] in tex
    assert pc["Sp5_N2000"]["L1_decimal"] in tex

    # 9. Every Lean declaration audited in AuditAxioms.lean appears in Appendix D
    decls = re.findall(r"#print axioms\s+(ShiftedTuranLP\.[A-Za-z0-9_]+)", audit)
    assert len(decls) == 15, f"Expected 15 audited Lean declarations, got {len(decls)}"
    for d in decls:
        escaped = d.replace("_", r"\_")
        assert escaped in tex, f"Lean declaration {d} missing from paper/main.tex"

    print(
        f"TEX_PARITY_ALL_PASS: {len(EVEN_WITNESSES_100)} even witnesses, "
        f"{len(ODD_WITNESSES_100)} odd witnesses, 6 sign grids, {len(decls)} Lean decls, "
        f"0 dashes, canonical Lluis Eriksson"
    )


if __name__ == "__main__":
    check_parity()

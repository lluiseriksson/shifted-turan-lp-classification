"""Check digit-for-digit parity between paper/main.tex and verified certificates,
plus branding, dash, citation, and Lean axiom-wording invariants."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

from certificates import (
    EVEN_WITNESSES_100,
    ODD_SIGN_GRID_S1_100,
    ODD_SIGN_GRID_S2_100,
    ODD_SIGN_GRID_S3_100,
    ODD_SIGN_GRID_S4_100,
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

    # 4. Every bibitem is cited at least once and every cite key exists
    bibitems = set(re.findall(r"\\bibitem\{([^}]+)\}", tex))
    cited: set[str] = set()
    for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in m.split(","):
            cited.add(k.strip())
    assert bibitems == cited, f"Bib/cite mismatch: uncited={bibitems - cited}, missing={cited - bibitems}"

    # 5. Every analytic constant & asymptotic bound matches cert_summary.json digit-for-digit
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

    # 6. Every even & odd Rouche table entry matches digit-for-digit
    rc = summary["positive_cases"]["rouche"]
    for r_str in ["1", "2", "3", "4", "5", "8"]:
        row = rc[r_str]
        for key in ["R_k0", "Phi_r", "Psi", "margin"]:
            assert row[key] in tex, f"Even Rouche r={r_str} {key}={row[key]} missing"
    orc = summary["positive_cases"]["odd_rouche"]
    for r_str in ["1", "2", "3", "4"]:
        row = orc[r_str]
        for key in ["R_k0", "Phi_tilde_r", "Psi_tilde", "margin"]:
            assert row[key] in tex, f"Odd Rouche r={r_str} {key}={row[key]} missing"
    assert summary["positive_cases"]["J2_9pi_4"] in tex

    # 7. Every even & odd sign-grid min_signed_interior and every grid integer present
    sgs = summary["positive_cases"]["sign_grids"]
    for r_str, grid in [
        ("1", SIGN_GRID_S1_100),
        ("2", SIGN_GRID_S2_100),
        ("3", SIGN_GRID_S3_100),
        ("4", SIGN_GRID_S4_100),
        ("5", SIGN_GRID_S5_100),
        ("8", SIGN_GRID_S8_100),
    ]:
        assert sgs[r_str]["min_signed_interior"] in tex
        for pt in grid:
            assert str(pt) in tex
    osgs = summary["positive_cases"]["odd_sign_grids"]
    for r_str, grid in [
        ("1", ODD_SIGN_GRID_S1_100),
        ("2", ODD_SIGN_GRID_S2_100),
        ("3", ODD_SIGN_GRID_S3_100),
        ("4", ODD_SIGN_GRID_S4_100),
    ]:
        assert osgs[r_str]["min_signed_interior"] in tex
        for pt in grid:
            assert str(pt) in tex

    # 8. All 153 even and 155 odd witness pairs present verbatim in tables
    for r, m in EVEN_WITNESSES_100.items():
        assert f"{r} & {m}" in tex, f"Even witness {r} & {m} missing"
    for r, m in ODD_WITNESSES_100.items():
        assert f"{r} & {m}" in tex, f"Odd witness {r} & {m} missing"

    # 9. Worst finite witnesses & polynomial counterexamples
    fw = summary["finite_witnesses"]
    assert fw["even_worst"]["h_r"] in tex
    assert fw["odd_worst"]["htilde_r"] in tex
    pc = summary["polynomial_counterexamples"]
    assert pc["S6_N400"]["L1_decimal"] in tex
    assert pc["Sp5_N2000"]["L1_decimal"] in tex

    # 10. Every Lean declaration audited in AuditAxioms.lean appears in Appendix D
    decls = re.findall(r"#print axioms\s+ShiftedTuranLP\.([A-Za-z0-9_]+)", audit)
    assert len(decls) == 18, f"Expected 18 audited Lean declarations, got {len(decls)}"
    for d in decls:
        escaped = d.replace("_", r"\_")
        assert escaped in tex, f"Lean declaration {d} missing from paper/main.tex"

    print(
        f"TEX_PARITY_ALL_PASS: {len(EVEN_WITNESSES_100)} even + {len(ODD_WITNESSES_100)} odd witnesses, "
        f"10 sign grids (6 even + 4 odd), {len(decls)} Lean decls, {len(bibitems)} matched bibitems, "
        f"0 dashes, canonical Lluis Eriksson"
    )


if __name__ == "__main__":
    check_parity()

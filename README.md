# Complete Classification of Shifted Turan Operators on the Laguerre-Polya Class and the Sporadic Island at $r = 8$

Author: **Lluis Eriksson**

This repository contains the manuscript and full multi-layer computational and formal verification suite resolving Fisk (2008, Question 2), Branden (2011, Section 5 Conjecture), and Yoshida (2013, Open Problem 3) for every integer $r \ge 0$:

- **Even-shifted Turan operator $S_r$:**
  $$S_r[\mathcal{L}\text{-}\mathcal{P}^+] \subseteq \mathcal{L}\text{-}\mathcal{P}^+ \cup \{0\} \iff S_r[\mathcal{P}_1^+] \subseteq \mathcal{P}_1^+ \cup \{0\} \iff r \in \{0, 1, 2, 3, 4, 5, 8\},$$
  establishing both the new preserving case $r = 5$ and the unexpected isolated sporadic island at $r = 8$ (with all zeros of $S_r[e^z]$ real, strictly negative, and simple for $r \in \{1, 2, 3, 4, 5, 8\}$), while $r = 6, 7$ and every $r \ge 9$ fail.
- **Odd-shifted Turan operator $\widetilde{S}_r$:**
  $$\widetilde{S}_r[\mathcal{L}\text{-}\mathcal{P}^+] \subseteq \mathcal{L}\text{-}\mathcal{P}^+ \cup \{0\} \iff \widetilde{S}_r[\mathcal{P}_1^+] \subseteq \mathcal{P}_1^+ \cup \{0\} \iff r \in \{0, 1, 2, 3, 4\},$$
  disproving Branden's 2011 Section 5 conjecture for every integer $r \ge 5$.
- **Explicit finite-degree polynomial counterexamples:**
  $S_6[(1+z)^{400}] \notin \mathcal{P}_1^+$ (exact rational Laguerre violation at $z = -42/160000$) and $\widetilde{S}_5[(1+z)^{2000}] \notin \mathcal{P}_1^+$ (certified 200-digit Arb violation at $z = -33/4000000$).

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Self-contained manuscript including all analytic proofs, rational brackets, Rouche table, all 6 sign-alternation grids, all 153 + 155 certified Laguerre witnesses, and the Lean 4 correspondence table.
- `verify/certificates.py`: Exact integer/rational certificates (zero-float AST `(0,0,0)`).
- `verify/verify_zero_float.py`: Zero-float AST `(0,0,0)` verifier using 200-digit `python-flint` (Arb) ball arithmetic and exact `fractions.Fraction` arithmetic.
- `verify/hp_check.py`: Independent 60-to-120-digit `mpmath` cross-check, argument-principle winding integration, and direct non-real zero location.
- `verify/check_tex_parity.py`: Digit-for-digit parity verifier between `paper/main.tex`, `verify/cert_summary.json`, `verify/certificates.py`, and `lean/AuditAxioms.lean`.
- `tests/test_verify.py`: Pytest suite (`pytest -W error`) including adversarial negative controls.
- `lean/`: Lean 4.36.0 (`Init`-only) formalization compiled with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, verified by `lean/AuditAxioms.lean` to depend only on standard axioms subset of `{propext, Quot.sound}`.

## Quick Verification

```bash
pip install -r requirements.txt
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_tex_parity.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).

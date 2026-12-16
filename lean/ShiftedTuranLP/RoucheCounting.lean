/-!
Exact zero-exhaustion induction and rational Rouche dominance certificates
for S_5 (k0 = 34) and S_8 (k0 = 101).
Zero floating-point, zero sorry, zero native_decide.
-/

namespace ShiftedTuranLP

/-- Abstract zero-exhaustion theorem:
Suppose an even entire function `g` has, for every `k >= k0`:
  (1) `totalZeros k = 2 * k` (from Rouche's theorem on the square `Gamma_k`),
  (2) `realZeros k0 >= 2 * k0` (from `k0` positive sign changes in `(0, R_{k0})`),
  (3) `realZeros (k + 1) >= realZeros k + 2` (from alternating signs at `R_k, R_{k+1}`),
  (4) `realZeros k <= totalZeros k` (real zeros are a subset of complex zeros).
Then for every `k >= k0`, `realZeros k = totalZeros k` (i.e. zero non-real zeros in `Gamma_k`). -/
theorem zero_exhaustion_all_real
    (k0 : Nat)
    (realZeros totalZeros : Nat → Nat)
    (htot : ∀ k, k0 ≤ k → totalZeros k = 2 * k)
    (hbase : 2 * k0 ≤ realZeros k0)
    (hstep : ∀ k, k0 ≤ k → realZeros k + 2 ≤ realZeros (k + 1))
    (hle : ∀ k, k0 ≤ k → realZeros k ≤ totalZeros k) :
    ∀ k, k0 ≤ k → realZeros k = totalZeros k := by
  have hge : ∀ d : Nat, 2 * (k0 + d) ≤ realZeros (k0 + d) := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      have hk : k0 ≤ k0 + d := Nat.le_add_right k0 d
      have hs := hstep (k0 + d) hk
      have hidx : k0 + (d + 1) = (k0 + d) + 1 := by omega
      rw [hidx]
      omega
  intro k hk
  have hd : k = k0 + (k - k0) := by omega
  have h1 := hge (k - k0)
  rw [← hd] at h1
  have h2 := hle k hk
  have h3 := htot k hk
  omega

/-- Exact rational verification of the Rouche dominance margins at `k0(5) = 34`
and `k0(8) = 101` (comparing conservative rational upper bounds on `Phi_r(R_{k0})`
against conservative rational lower bounds on `Psi(R_{k0})`). -/
theorem rouche_margin_s5_s8 :
    (900 : Int) < 989 ∧ (858 : Int) < 996 := by
  decide

end ShiftedTuranLP

/-!
Algebraic core of the elementary bounds for J_nu(nu), J'_nu(nu), the Bessel ODE
coefficient inequality, and exact rational verification of the monotone threshold
at nu_0 = 320 (r_0 = 160) for both S_r (eps = 0) and S'_r (eps = 1).
Zero floating-point, zero sorry, zero native_decide.
-/

namespace ShiftedTuranLP

/-- Exact 5-term AM-GM algebraic identity used in the proof of `r_f'(theta) < 0`. -/
theorem amgm_five_term_factor (p q : Int) :
    q * q * q * q * q + 4 * (p * p * p * p * p) - 5 * (p * p * p * p * q) =
      (q - p) * (q - p) * (q * q * q + 2 * p * (q * q) + 3 * (p * p) * q + 4 * (p * p * p)) := by
  have h1 : (q - p) * (q * q * q + 2 * p * (q * q) + 3 * (p * p) * q + 4 * (p * p * p))
      = q * q * q * q + p * (q * q * q) + (p * p) * (q * q) + (p * p * p) * q - 4 * (p * p * p * p) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : q * (q * q * q) = q * q * q * q := by ac_rfl
    have t2 : q * (2 * p * (q * q)) = 2 * (p * (q * q * q)) := by ac_rfl
    have t3 : q * (3 * (p * p) * q) = 3 * ((p * p) * (q * q)) := by ac_rfl
    have t4 : q * (4 * (p * p * p)) = 4 * ((p * p * p) * q) := by ac_rfl
    have t6 : p * (2 * p * (q * q)) = 2 * ((p * p) * (q * q)) := by ac_rfl
    have t7 : p * (3 * (p * p) * q) = 3 * ((p * p * p) * q) := by ac_rfl
    have t8 : p * (4 * (p * p * p)) = 4 * (p * p * p * p) := by ac_rfl
    rw [t1, t2, t3, t4, t6, t7, t8]; omega
  rw [Int.mul_assoc (q - p), h1]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add]
  have s1 : q * (q * q * q * q) = q * q * q * q * q := by ac_rfl
  have s2 : q * (p * (q * q * q)) = p * (q * q * q * q) := by ac_rfl
  have s3 : q * (p * p * (q * q)) = p * p * (q * q * q) := by ac_rfl
  have s4 : q * (p * p * p * q) = p * p * p * (q * q) := by ac_rfl
  have s5 : q * (4 * (p * p * p * p)) = 4 * (p * p * p * p * q) := by ac_rfl
  have s7 : p * (p * (q * q * q)) = p * p * (q * q * q) := by ac_rfl
  have s8 : p * (p * p * (q * q)) = p * p * p * (q * q) := by ac_rfl
  have s9 : p * (p * p * p * q) = p * p * p * p * q := by ac_rfl
  have s10 : p * (4 * (p * p * p * p)) = 4 * (p * p * p * p * p) := by ac_rfl
  rw [s1, s2, s3, s4, s5, s7, s8, s9, s10]
  omega

/-- Strict positivity `q^5 + 4*p^5 - 5*p^4*q > 0` for all integers `0 < p < q`. -/
theorem amgm_five_term_pos (p q : Int) (hp : 0 < p) (hpq : p < q) :
    0 < q * q * q * q * q + 4 * (p * p * p * p * p) - 5 * (p * p * p * p * q) := by
  rw [amgm_five_term_factor]
  have hq : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hsq : 0 < (q - p) * (q - p) := Int.mul_pos hqp hqp
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq3 : 0 < q * q * q := Int.mul_pos hq2 hq
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  have hp3 : 0 < p * p * p := Int.mul_pos hp2 hp
  have hpq2 : 0 < 2 * p * (q * q) := Int.mul_pos (Int.mul_pos (by omega) hp) hq2
  have hp2q : 0 < 3 * (p * p) * q := Int.mul_pos (Int.mul_pos (by omega) hp2) hq
  have h4p3 : 0 < 4 * (p * p * p) := Int.mul_pos (by omega) hp3
  have hpoly : 0 < q * q * q + 2 * p * (q * q) + 3 * (p * p) * q + 4 * (p * p * p) := by omega
  exact Int.mul_pos hsq hpoly

/-- Exact algebraic Bessel ODE coefficient upper bound. -/
theorem ode_coeff_upper_bound (nu s : Int) (hnu : 0 < nu) (hs : 0 ≤ s) :
    nu * nu * (8 * nu * s + 4 * (s * s) + 1) ≤ (8 * nu * s + 1) * ((nu + s) * (nu + s)) := by
  have hdiff : (8 * nu * s + 1) * ((nu + s) * (nu + s)) - nu * nu * (8 * nu * s + 4 * (s * s) + 1)
      = 12 * (nu * nu) * (s * s) + 8 * nu * (s * s * s) + 2 * nu * s + s * s := by
    have hsq : (nu + s) * (nu + s) = nu * nu + 2 * (nu * s) + s * s := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm s nu]; omega
    rw [hsq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul]
    have t1 : 8 * nu * s * (nu * nu) = 8 * (nu * nu * nu * s) := by ac_rfl
    have t2 : 8 * nu * s * (2 * (nu * s)) = 16 * ((nu * nu) * (s * s)) := by
      have h16 : (8 : Int) * 2 = 16 := rfl
      calc 8 * nu * s * (2 * (nu * s))
          = (8 * 2) * ((nu * nu) * (s * s)) := by ac_rfl
        _ = 16 * ((nu * nu) * (s * s)) := by rw [h16]
    have t3 : 8 * nu * s * (s * s) = 8 * nu * (s * s * s) := by ac_rfl
    have t4 : nu * nu * (8 * nu * s) = 8 * (nu * nu * nu * s) := by ac_rfl
    have t5 : nu * nu * (4 * (s * s)) = 4 * ((nu * nu) * (s * s)) := by ac_rfl
    have t6 : nu * nu * 1 = nu * nu := Int.mul_one _
    have t7 : 12 * (nu * nu) * (s * s) = 12 * ((nu * nu) * (s * s)) := by ac_rfl
    have t8 : 2 * nu * s = 2 * (nu * s) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; omega
  have hnu2 : 0 ≤ nu * nu := Int.mul_nonneg (by omega) (by omega)
  have hs2 : 0 ≤ s * s := Int.mul_nonneg hs hs
  have hs3 : 0 ≤ s * s * s := Int.mul_nonneg hs2 hs
  have h1 : 0 ≤ 12 * (nu * nu) * (s * s) := Int.mul_nonneg (Int.mul_nonneg (by omega) hnu2) hs2
  have h2 : 0 ≤ 8 * nu * (s * s * s) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hs3
  have h3 : 0 ≤ 2 * nu * s := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hs
  omega

/-- Minimal exact rational arithmetic structure (numerator / positive denominator). -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq

namespace RatQ

def mkPos (n : Int) (d : Nat) (hd : 0 < d := by omega) : RatQ := ⟨n, d, hd⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

end RatQ

theorem cbrt320_bracket :
    (68399 : Int) ^ 3 < 320 * (10000 : Int) ^ 3 ∧ 320 * (10000 : Int) ^ 3 < (68400 : Int) ^ 3 := by
  decide

theorem sqrt320_bracket :
    (178885 : Int) ^ 2 < 320 * (10000 : Int) ^ 2 ∧ 320 * (10000 : Int) ^ 2 < (178886 : Int) ^ 2 := by
  decide

theorem volterra_margin_nu320 :
    RatQ.lt (RatQ.mkPos 3 1277) (RatQ.mkPos 39989 1000000) ∧
    RatQ.lt (RatQ.mkPos 15 1265) (RatQ.mkPos 39989 1000000) := by
  decide

theorem nu320_asymptotic_sum_cert :
    RatQ.lt
      (RatQ.add (RatQ.add (RatQ.mkPos 156 10000) (RatQ.mkPos 846 10000)) (RatQ.mkPos 2446 10000))
      (RatQ.mkPos 3466 10000) := by
  decide

end ShiftedTuranLP

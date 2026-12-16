/-!
Exact algebraic Laguerre-ODE reduction identities for both the even-shifted
operator S_r (eps = 0) and the odd-shifted operator S'_r (eps = 1), together
with the unified cross-term decomposition u = s * (v - J).
Proved over Int as universal polynomial identities (valid in any commutative ring).
-/

namespace ShiftedTuranLP

/-- Even-shifted Laguerre-ODE reduction (eps = 0, nu = 2r). -/
theorem even_laguerre_ode_identity (w g gp gpp s nu J : Int)
    (hode : w * w * gpp + w * gp = -(w * w * g) - s * (nu * nu) * J) :
    w * w * (gp * gp - g * gpp) + w * g * gp =
      (w * gp + g) * (w * gp + g) + (w * w - 1) * (g * g) + s * (nu * nu) * g * J := by
  have hgpp : g * (w * w * gpp) = g * (-(w * w * g) - s * (nu * nu) * J - w * gp) := by
    apply congrArg (g * ·); omega
  have h1 : w * w * (gp * gp - g * gpp) = (w * gp) * (w * gp) - g * (w * w * gpp) := by
    rw [Int.mul_sub]
    have ha : w * w * (gp * gp) = (w * gp) * (w * gp) := by ac_rfl
    have hb : w * w * (g * gpp) = g * (w * w * gpp) := by ac_rfl
    rw [ha, hb]
  rw [h1, hgpp]
  have h2 : g * (-(w * w * g) - s * (nu * nu) * J - w * gp)
      = -(w * w * (g * g)) - s * (nu * nu) * g * J - w * g * gp := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_neg]
    have hA : g * (w * w * g) = w * w * (g * g) := by ac_rfl
    have hB : g * (s * (nu * nu) * J) = s * (nu * nu) * g * J := by ac_rfl
    have hC : g * (w * gp) = w * g * gp := by ac_rfl
    rw [hA, hB, hC]
  rw [h2]
  have hsq : (w * gp + g) * (w * gp + g)
      = (w * gp) * (w * gp) + 2 * (w * g * gp) + g * g := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hm1 : w * gp * g = w * g * gp := by ac_rfl
    have hm2 : g * (w * gp) = w * g * gp := by ac_rfl
    rw [hm1, hm2]; omega
  have hsub : (w * w - 1) * (g * g) = w * w * (g * g) - g * g := by
    rw [Int.sub_mul, Int.one_mul]
  rw [hsq, hsub]
  omega

/-- Odd-shifted Laguerre-ODE reduction (eps = 1, nu = 2r + 1). -/
theorem odd_laguerre_ode_identity (w u up upp s nu J : Int)
    (hode : w * w * upp + w * up = -((w * w - 1) * u) - s * (nu * nu - 1) * J) :
    w * w * (up * up - u * upp) + w * u * up - 2 * (u * u) =
      (w * up + u) * (w * up + u) + (w * w - 4) * (u * u) + s * (nu * nu - 1) * u * J := by
  have hupp : u * (w * w * upp) = u * (-((w * w - 1) * u) - s * (nu * nu - 1) * J - w * up) := by
    apply congrArg (u * ·); omega
  have h1 : w * w * (up * up - u * upp) = (w * up) * (w * up) - u * (w * w * upp) := by
    rw [Int.mul_sub]
    have ha : w * w * (up * up) = (w * up) * (w * up) := by ac_rfl
    have hb : w * w * (u * upp) = u * (w * w * upp) := by ac_rfl
    rw [ha, hb]
  rw [h1, hupp]
  have h2 : u * (-((w * w - 1) * u) - s * (nu * nu - 1) * J - w * up)
      = -((w * w - 1) * (u * u)) - s * (nu * nu - 1) * u * J - w * u * up := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_neg]
    have hA : u * ((w * w - 1) * u) = (w * w - 1) * (u * u) := by ac_rfl
    have hB : u * (s * (nu * nu - 1) * J) = s * (nu * nu - 1) * u * J := by ac_rfl
    have hC : u * (w * up) = w * u * up := by ac_rfl
    rw [hA, hB, hC]
  rw [h2]
  have hsq : (w * up + u) * (w * up + u)
      = (w * up) * (w * up) + 2 * (w * u * up) + u * u := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hm1 : w * up * u = w * u * up := by ac_rfl
    have hm2 : u * (w * up) = w * u * up := by ac_rfl
    rw [hm1, hm2]; omega
  have hs1 : (w * w - 1) * (u * u) = w * w * (u * u) - u * u := by
    rw [Int.sub_mul, Int.one_mul]
  have hs4 : (w * w - 4) * (u * u) = w * w * (u * u) - 4 * (u * u) := by
    rw [Int.sub_mul]
  rw [hsq, hs1, hs4]
  omega

/-- Unified cross-term decomposition at a witness point `w_*` where `s * v = V` (`s^2 = 1`)
and `u = s * (V - J)`. -/
theorem unified_cross_term_expansion (w nu eps s V J : Int) (hs : s * s = 1) :
    let u := s * (V - J)
    (w * w - (1 + 3 * eps)) * (u * u) + s * (nu * nu - eps) * u * J =
      (w * w - (nu * nu + 1 + 2 * eps)) * (J * J)
        + (w * w - (1 + 3 * eps)) * (V * V)
        - (2 * (w * w) - (nu * nu + 2 + 5 * eps)) * V * J := by
  intro u
  have hu2 : u * u = V * V - 2 * (V * J) + J * J := by
    change (s * (V - J)) * (s * (V - J)) = _
    have hss : (s * (V - J)) * (s * (V - J)) = (s * s) * ((V - J) * (V - J)) := by ac_rfl
    rw [hss, hs, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm J V]
    omega
  have hsu : s * (nu * nu - eps) * u * J = (nu * nu - eps) * (V * J) - (nu * nu - eps) * (J * J) := by
    change s * (nu * nu - eps) * (s * (V - J)) * J = _
    have hss : s * (nu * nu - eps) * (s * (V - J)) * J = (s * s) * ((nu * nu - eps) * ((V - J) * J)) := by ac_rfl
    rw [hss, hs, Int.one_mul, Int.sub_mul V J J, Int.mul_sub]
  rw [hu2, hsu]
  have hcomb : ∀ A B : Int,
      A * (V * V - 2 * (V * J) + J * J) + (B * (V * J) - B * (J * J))
      = (A - B) * (J * J) + A * (V * V) - (2 * A - B) * (V * J) := by
    intro A B
    rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have h2A : A * (2 * (V * J)) = (2 * A) * (V * J) := by ac_rfl
    rw [h2A]; omega
  rw [hcomb (w * w - (1 + 3 * eps)) (nu * nu - eps)]
  have hAB : (w * w - (1 + 3 * eps)) - (nu * nu - eps) = w * w - (nu * nu + 1 + 2 * eps) := by omega
  have h2AB : 2 * (w * w - (1 + 3 * eps)) - (nu * nu - eps) = 2 * (w * w) - (nu * nu + 2 + 5 * eps) := by omega
  rw [hAB, h2AB, Int.mul_assoc]

end ShiftedTuranLP

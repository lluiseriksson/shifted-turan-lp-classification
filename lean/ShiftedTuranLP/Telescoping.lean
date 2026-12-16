/-!
Exact algebraic Bessel telescoping identities and summation formulas
for the even-shifted Turan operator generating function
  g_r(w) = J_0(w) - (-1)^r J_{2r}(w).
All proofs use Lean 4 Init only (complete kernel-checked proofs).
-/

namespace ShiftedTuranLP

def altSign (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

theorem altSign_zero : altSign 0 = 1 := rfl

theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  unfold altSign
  omega

/-- Finite sum `∑_{k=0}^{n-1} f k`. -/
def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumFin f n + f n

theorem sumFin_add (f g : Nat → Int) (n : Nat) :
    sumFin (fun k => f k + g k) n = sumFin f n + sumFin g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumFin (fun k => c * f k) n = c * sumFin f n := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_odd_squares (n : Nat) :
    sumFin (fun j => ((2 * j + 1 : Nat) : Int)) n = (n : Int) * (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.mul_add, Int.mul_add]
    omega

/-- Exact first Bessel telescoping identity:
  `w * (J 0 - (-1)^r * J (2*r)) = 2 * ∑_{j=0}^{r-1} (-1)^j * (2j + 1) * J (2j + 1)`. -/
theorem bessel_first_telescoping (w : Int) (J : Nat → Int)
    (hrec : ∀ n : Nat, w * (J n + J (n + 2)) = 2 * ((n + 1 : Nat) : Int) * J (n + 1)) :
    ∀ r : Nat,
      w * (J 0 - altSign r * J (2 * r)) =
        2 * sumFin (fun j => altSign j * ((2 * j + 1 : Nat) : Int) * J (2 * j + 1)) r := by
  intro r
  induction r with
  | zero => simp [altSign, sumFin]
  | succ r ih =>
    simp only [sumFin, Int.mul_add, ← ih]
    have h2 : 2 * (altSign r * ((2 * r + 1 : Nat) : Int) * J (2 * r + 1))
        = altSign r * (2 * ((2 * r + 1 : Nat) : Int) * J (2 * r + 1)) := by ac_rfl
    rw [h2, ← hrec (2 * r), altSign_succ]
    have hidx : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [hidx]
    have h1 : altSign r * (w * (J (2 * r) + J (2 * r + 2)))
        = w * (altSign r * J (2 * r) + altSign r * J (2 * r + 2)) := by
      rw [Int.mul_left_comm, Int.mul_add]
    rw [h1, ← Int.mul_add]
    apply congrArg (w * ·)
    rw [Int.neg_mul]
    omega

/-- Auxiliary telescoping for odd-index differences:
  `w * ((-1)^j * J (2j + 1) - J 1) = 2 * ∑_{m=1}^{j} (-1)^m * (2m) * J (2m)`. -/
theorem bessel_odd_diff_telescoping (w : Int) (J : Nat → Int)
    (hrec : ∀ n : Nat, w * (J n + J (n + 2)) = 2 * ((n + 1 : Nat) : Int) * J (n + 1)) :
    ∀ j : Nat,
      w * (altSign j * J (2 * j + 1) - J 1) =
        2 * sumFin (fun k => altSign (k + 1) * ((2 * (k + 1) : Nat) : Int) * J (2 * (k + 1))) j := by
  intro j
  induction j with
  | zero => simp [altSign, sumFin]
  | succ j ih =>
    simp only [sumFin, Int.mul_add, ← ih]
    have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    have h2 : 2 * (altSign (j + 1) * ((2 * (j + 1) : Nat) : Int) * J (2 * (j + 1)))
        = altSign (j + 1) * (2 * ((2 * j + 1 + 1 : Nat) : Int) * J (2 * j + 1 + 1)) := by
      rw [hidx]; ac_rfl
    rw [h2, ← hrec (2 * j + 1), altSign_succ]
    have hidx2 : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
    rw [hidx2]
    have h1 : (-altSign j) * (w * (J (2 * j + 1) + J (2 * j + 1 + 2)))
        = w * ((-altSign j) * J (2 * j + 1) + (-altSign j) * J (2 * j + 1 + 2)) := by
      rw [Int.mul_left_comm, Int.mul_add]
    rw [h1, ← Int.mul_add]
    apply congrArg (w * ·)
    rw [Int.neg_mul, Int.neg_mul]
    omega

/-- Double-sum interchange. -/
theorem sum_interchange_odd (c : Nat → Int) (r : Nat) :
    sumFin (fun j => ((2 * j + 1 : Nat) : Int) * sumFin c j) r =
      sumFin (fun k => (((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * c k)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hzero : (((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int) - ((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int)) * c r = 0 := by
      simp
    simp only [sumFin, ih, hzero, Int.add_zero]
    have hstep : ∀ n : Nat,
        sumFin (fun k => (((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * c k)) n
        + ((2 * r + 1 : Nat) : Int) * sumFin c n
        = sumFin (fun k => ((((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * c k)) n := by
      intro n
      induction n with
      | zero => simp [sumFin]
      | succ n ihn =>
        simp only [sumFin, Int.mul_add]
        have hrearr :
            (sumFin (fun k => (((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * c k)) n
              + (((r : Int) * (r : Int) - ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * c n))
            + (((2 * r + 1 : Nat) : Int) * sumFin c n + ((2 * r + 1 : Nat) : Int) * c n)
            = (sumFin (fun k => (((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * c k)) n
              + ((2 * r + 1 : Nat) : Int) * sumFin c n)
            + ((((r : Int) * (r : Int) - ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) + ((2 * r + 1 : Nat) : Int)) * c n) := by
          rw [Int.add_mul]
          omega
        rw [hrearr, ihn]
        apply congrArg (_ + ·)
        apply congrArg (· * c n)
        have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
        rw [hr1, Int.add_mul, Int.mul_add, Int.mul_add]
        omega
    exact hstep r

/-- Exact second Bessel telescoping identity:
  `w^2 * (J 0 - (-1)^r J_{2r}) - 2 r^2 w J 1 = 8 * ∑_{m=1}^{r-1} (-1)^m m (r^2 - m^2) J_{2m}`. -/
theorem bessel_second_telescoping (w : Int) (J : Nat → Int)
    (hrec : ∀ n : Nat, w * (J n + J (n + 2)) = 2 * ((n + 1 : Nat) : Int) * J (n + 1))
    (r : Nat) :
    w * (w * (J 0 - altSign r * J (2 * r))) - 2 * ((r : Int) * (r : Int)) * (w * J 1) =
      8 * sumFin (fun k =>
        altSign (k + 1) * ((k + 1 : Nat) : Int)
          * ((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int))
          * J (2 * (k + 1))) r := by
  rw [bessel_first_telescoping w J hrec r]
  have h1 : w * (2 * sumFin (fun j => altSign j * ((2 * j + 1 : Nat) : Int) * J (2 * j + 1)) r)
      - 2 * ((r : Int) * (r : Int)) * (w * J 1)
      = 2 * sumFin (fun j => ((2 * j + 1 : Nat) : Int) * (w * (altSign j * J (2 * j + 1) - J 1))) r := by
    have hsplit : sumFin (fun j => ((2 * j + 1 : Nat) : Int) * (w * (altSign j * J (2 * j + 1) - J 1))) r
        = w * sumFin (fun j => altSign j * ((2 * j + 1 : Nat) : Int) * J (2 * j + 1)) r
          - (w * J 1) * sumFin (fun j => ((2 * j + 1 : Nat) : Int)) r := by
      clear hrec
      induction r with
      | zero => simp [sumFin]
      | succ r ih =>
        simp only [sumFin, ih]
        have hterm : ((2 * r + 1 : Nat) : Int) * (w * (altSign r * J (2 * r + 1) - J 1))
            = w * (altSign r * ((2 * r + 1 : Nat) : Int) * J (2 * r + 1))
              - (w * J 1) * ((2 * r + 1 : Nat) : Int) := by
          rw [Int.mul_sub, Int.mul_sub]
          have ha : ((2 * r + 1 : Nat) : Int) * (w * (altSign r * J (2 * r + 1)))
              = w * (altSign r * ((2 * r + 1 : Nat) : Int) * J (2 * r + 1)) := by ac_rfl
          have hb : ((2 * r + 1 : Nat) : Int) * (w * J 1) = (w * J 1) * ((2 * r + 1 : Nat) : Int) := by ac_rfl
          rw [ha, hb]
        rw [hterm, Int.mul_add, Int.mul_add]
        omega
    rw [hsplit, sumFin_odd_squares r, Int.mul_sub]
    have h2 : w * (2 * sumFin (fun j => altSign j * ((2 * j + 1 : Nat) : Int) * J (2 * j + 1)) r)
        = 2 * (w * sumFin (fun j => altSign j * ((2 * j + 1 : Nat) : Int) * J (2 * j + 1)) r) := by ac_rfl
    have h3 : 2 * ((r : Int) * (r : Int)) * (w * J 1)
        = 2 * ((w * J 1) * ((r : Int) * (r : Int))) := by ac_rfl
    rw [h2, h3]
  rw [h1]
  have hsub :
      sumFin (fun j => ((2 * j + 1 : Nat) : Int) * (w * (altSign j * J (2 * j + 1) - J 1))) r
      = 2 * sumFin (fun j => ((2 * j + 1 : Nat) : Int) *
          sumFin (fun k => altSign (k + 1) * ((2 * (k + 1) : Nat) : Int) * J (2 * (k + 1))) j) r := by
    rw [← sumFin_mul_left]
    clear h1
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [sumFin, ih]
      apply congrArg (_ + ·)
      rw [bessel_odd_diff_telescoping w J hrec r]
      ac_rfl
  rw [hsub, sum_interchange_odd, ← Int.mul_assoc]
  have h4 : (2 : Int) * 2 = 4 := rfl
  rw [h4, ← sumFin_mul_left, ← sumFin_mul_left]
  clear hrec h1 hsub h4
  have hpoint : ∀ n : Nat,
      sumFin (fun k => 4 * ((((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int))
        * (altSign (k + 1) * ((2 * (k + 1) : Nat) : Int) * J (2 * (k + 1)))))) n
      = sumFin (fun k => 8 * (altSign (k + 1) * ((k + 1 : Nat) : Int)
        * ((r : Int) * (r : Int) - ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int))
        * J (2 * (k + 1)))) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn =>
      simp only [sumFin, ihn]
      apply congrArg (_ + ·)
      have h2k : ((2 * (n + 1) : Nat) : Int) = 2 * ((n + 1 : Nat) : Int) := by omega
      rw [h2k]
      have h8 : (4 : Int) * 2 = 8 := rfl
      calc 4 * (((r : Int) * (r : Int) - ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int))
            * (altSign (n + 1) * (2 * ((n + 1 : Nat) : Int)) * J (2 * (n + 1))))
          = (4 * 2) * (altSign (n + 1) * ((n + 1 : Nat) : Int)
            * ((r : Int) * (r : Int) - ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int))
            * J (2 * (n + 1))) := by ac_rfl
        _ = 8 * (altSign (n + 1) * ((n + 1 : Nat) : Int)
            * ((r : Int) * (r : Int) - ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int))
            * J (2 * (n + 1))) := by rw [h8]
  exact hpoint r

/-- Exact closed-form sum `4 * ∑_{m=0}^{r-1} m * (r^2 - m^2) = r^2 * (r^2 - 1)` for all `r : Nat`. -/
theorem sum_m_r2_sub_m2 (r : Nat) :
    4 * sumFin (fun m => (m : Int) * ((r : Int) * (r : Int) - (m : Int) * (m : Int))) r
      = (r : Int) * (r : Int) * ((r : Int) * (r : Int) - 1) := by
  have hlin : ∀ n : Nat, 2 * sumFin (fun m => (m : Int)) n = (n : Int) * ((n : Int) - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sumFin, Int.mul_add, ih]
      have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hn]
      have hx : (n : Int) + 1 - 1 = (n : Int) := by omega
      rw [hx, Int.add_mul, Int.mul_sub]
      omega
  have hcub : ∀ n : Nat, 4 * sumFin (fun m => (m : Int) * (m : Int) * (m : Int)) n
      = (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sumFin, Int.mul_add, ih]
      have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hn]
      have hx : (n : Int) + 1 - 1 = (n : Int) := by omega
      rw [hx]
      have hL : (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) + 4 * ((n : Int) * (n : Int) * (n : Int))
          = (n : Int) * (n : Int) * (((n : Int) - 1) * ((n : Int) - 1) + 4 * (n : Int)) := by
        rw [Int.mul_add]
        have ha : (n : Int) * (n : Int) * ((n : Int) - 1) * ((n : Int) - 1)
            = (n : Int) * (n : Int) * (((n : Int) - 1) * ((n : Int) - 1)) := by ac_rfl
        have hb : 4 * ((n : Int) * (n : Int) * (n : Int))
            = (n : Int) * (n : Int) * (4 * (n : Int)) := by ac_rfl
        rw [ha, hb]
      have hR : ((n : Int) + 1) * ((n : Int) + 1) * (n : Int) * (n : Int)
          = (n : Int) * (n : Int) * (((n : Int) + 1) * ((n : Int) + 1)) := by ac_rfl
      rw [hL, hR]
      apply congrArg ((n : Int) * (n : Int) * ·)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
  have hsplit : ∀ n : Nat,
      sumFin (fun m => (m : Int) * ((r : Int) * (r : Int) - (m : Int) * (m : Int))) n
      = (r : Int) * (r : Int) * sumFin (fun m => (m : Int)) n
        - sumFin (fun m => (m : Int) * (m : Int) * (m : Int)) n := by
    intro n
    induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      simp only [sumFin, ih, Int.mul_add]
      have hterm : (n : Int) * ((r : Int) * (r : Int) - (n : Int) * (n : Int))
          = (r : Int) * (r : Int) * (n : Int) - (n : Int) * (n : Int) * (n : Int) := by
        rw [Int.mul_sub]
        have ha : (n : Int) * ((r : Int) * (r : Int)) = (r : Int) * (r : Int) * (n : Int) := by ac_rfl
        have hb : (n : Int) * ((n : Int) * (n : Int)) = (n : Int) * (n : Int) * (n : Int) := by ac_rfl
        rw [ha, hb]
      rw [hterm]
      omega
  rw [hsplit r, Int.mul_sub]
  have hA : 4 * ((r : Int) * (r : Int) * sumFin (fun m => (m : Int)) r)
      = 2 * ((r : Int) * (r : Int)) * (2 * sumFin (fun m => (m : Int)) r) := by
    have h4 : (2 : Int) * 2 = 4 := rfl
    calc 4 * ((r : Int) * (r : Int) * sumFin (fun m => (m : Int)) r)
        = (2 * 2) * ((r : Int) * (r : Int) * sumFin (fun m => (m : Int)) r) := by rw [h4]
      _ = 2 * ((r : Int) * (r : Int)) * (2 * sumFin (fun m => (m : Int)) r) := by ac_rfl
  rw [hA, hlin r, hcub r]
  have hE1 : 2 * ((r : Int) * (r : Int)) * ((r : Int) * ((r : Int) - 1))
      - (r : Int) * (r : Int) * ((r : Int) - 1) * ((r : Int) - 1)
      = (r : Int) * (r : Int) * ((r : Int) - 1) * (2 * (r : Int) - ((r : Int) - 1)) := by
    have ha : 2 * ((r : Int) * (r : Int)) * ((r : Int) * ((r : Int) - 1))
        = (r : Int) * (r : Int) * ((r : Int) - 1) * (2 * (r : Int)) := by ac_rfl
    rw [ha, ← Int.mul_sub]
  rw [hE1]
  have hE2 : 2 * (r : Int) - ((r : Int) - 1) = (r : Int) + 1 := by omega
  rw [hE2, Int.mul_assoc ((r : Int) * (r : Int)) ((r : Int) - 1) ((r : Int) + 1)]
  apply congrArg ((r : Int) * (r : Int) * ·)
  rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  omega


/-- Odd first-step telescoping (Lemma 3.1(ii)):
    `∑_{m=0}^{r-1} (-1)^m (J(2m+1) + J(2m+3)) = J(1) - (-1)^r J(2r+1)`. -/
theorem bessel_odd_first_telescoping (J : Nat → Int) (r : Nat) :
    sumFin (fun m => altSign m * (J (2 * m + 1) + J (2 * m + 3))) r =
      J 1 - altSign r * J (2 * r + 1) := by
  induction r with
  | zero =>
    simp [sumFin, altSign_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, altSign_succ, Int.mul_add, Int.neg_mul]
    have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    rw [hidx]
    omega

/-- Odd second-step telescoping inner sum:
    `∑_{j=0}^{m-1} (-1)^{j+1} (J(2j+2) + J(2j+4)) = (-1)^m J(2m+2) - J(2)`. -/
theorem bessel_odd_second_telescoping (J : Nat → Int) (m : Nat) :
    sumFin (fun j => altSign (j + 1) * (J (2 * j + 2) + J (2 * j + 4))) m =
      altSign m * J (2 * m + 2) - J 2 := by
  induction m with
  | zero =>
    simp [sumFin, altSign_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, altSign_succ, Int.mul_add, Int.neg_mul]
    have hidx : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [hidx]
    omega

private theorem sumFin_odd_cubic (k : Nat) :
    2 * sumFin (fun j => ((2 * (j : Int) + 1) * ((j : Int) * ((j : Int) + 1)))) k =
      (k : Int) * (k : Int) * ((k : Int) + 1) * ((k : Int) - 1) := by
  induction k with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [Int.mul_add, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]
    have hpoly : ∀ (x : Int),
        x * x * (x + 1) * (x - 1) + 2 * ((2 * x + 1) * (x * (x + 1))) =
        (x + 1) * (x + 1) * (x + 1 + 1) * (x + 1 - 1) := by
      intro x
      have h1 : x * x * (x + 1) * (x - 1) = x * x * x * x - x * x := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_one, Int.add_mul]
        omega
      have h2 : 2 * ((2 * x + 1) * (x * (x + 1))) = 4 * (x * x * x) + 6 * (x * x) + 2 * x := by
        rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_add, Int.mul_add]
        have b1 : 2 * (2 * x * (x * x)) = 4 * (x * x * x) := by
          have : 2 * (2 * x * (x * x)) = (2 * 2) * (x * x * x) := by ac_rfl
          omega
        have b2 : 2 * (2 * x * x) = 4 * (x * x) := by
          have : 2 * (2 * x * x) = (2 * 2) * (x * x) := by ac_rfl
          omega
        omega
      have h3 : (x + 1) * (x + 1) * (x + 1 + 1) * (x + 1 - 1) =
          x * x * x * x + 4 * (x * x * x) + 5 * (x * x) + 2 * x := by
        have c0 : x + 1 - 1 = x := by omega
        have c1 : x + 1 + 1 = x + 2 := by omega
        rw [c0, c1]
        have c2 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
        rw [c2]
        have c3 : (x * x + 2 * x + 1) * (x + 2) = x * x * x + 4 * (x * x) + 5 * x + 2 := by
          rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
          have d1 : 2 * x * x = 2 * (x * x) := by ac_rfl
          have d2 : x * x * 2 = 2 * (x * x) := by ac_rfl
          have d3 : 2 * x * 2 = 4 * x := by ac_rfl
          omega
        rw [c3, Int.add_mul, Int.add_mul, Int.add_mul]
        have d4 : 4 * (x * x) * x = 4 * (x * x * x) := by ac_rfl
        have d5 : 5 * x * x = 5 * (x * x) := by ac_rfl
        omega
      rw [h1, h2, h3]
      omega
    exact hpoly (n : Int)

private theorem sumFin_odd_linear_split (R : Int) (k : Nat) :
    sumFin (fun j => (2 * (j : Int) + 1) * (R - (j : Int) * ((j : Int) + 1))) k =
      R * sumFin (fun j => ((2 * j + 1 : Nat) : Int)) k -
      sumFin (fun j => (2 * (j : Int) + 1) * ((j : Int) * ((j : Int) + 1))) k := by
  induction k with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.mul_sub]
    have h1 : ((2 * n + 1 : Nat) : Int) = 2 * (n : Int) + 1 := by omega
    rw [h1]
    have h2 : (2 * (n : Int) + 1) * R = R * (2 * (n : Int) + 1) := by ac_rfl
    have h3 := Int.mul_add R (sumFin (fun j => ((2 * j + 1 : Nat) : Int)) n) (2 * (n : Int) + 1)
    omega

/-- Exact closed form for the odd second-telescoping weight sum:
    `2 * ∑_{j=1}^{r-1} (2j+1)*(r*(r+1) - j*(j+1)) = (r-1)*r*(r+1)*(r+2)`. -/
theorem sum_odd_telescoping (r : Nat) :
    2 * (sumFin (fun j => (2 * (j : Int) + 1) * ((r : Int) * ((r : Int) + 1) - (j : Int) * ((j : Int) + 1))) r
          - (r : Int) * ((r : Int) + 1)) =
      ((r : Int) - 1) * (r : Int) * ((r : Int) + 1) * ((r : Int) + 2) := by
  rw [sumFin_odd_linear_split, sumFin_odd_squares]
  have hcub := sumFin_odd_cubic r
  have hsub : 2 * (((r : Int) * ((r : Int) + 1)) * ((r : Int) * (r : Int)) -
      sumFin (fun j => (2 * (j : Int) + 1) * ((j : Int) * ((j : Int) + 1))) r -
      (r : Int) * ((r : Int) + 1)) =
      2 * (((r : Int) * ((r : Int) + 1)) * ((r : Int) * (r : Int))) -
      2 * sumFin (fun j => (2 * (j : Int) + 1) * ((j : Int) * ((j : Int) + 1))) r -
      2 * ((r : Int) * ((r : Int) + 1)) := by omega
  rw [hsub, hcub]
  have hpoly : ∀ (x : Int),
      2 * (x * (x + 1) * (x * x)) - x * x * (x + 1) * (x - 1) - 2 * (x * (x + 1)) =
      (x - 1) * x * (x + 1) * (x + 2) := by
    intro x
    have h1 : 2 * (x * (x + 1) * (x * x)) = 2 * (x * x * x * x) + 2 * (x * x * x) := by
      rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_add]
      have a1 : x * x * (x * x) = x * x * x * x := by ac_rfl
      have a2 : x * (x * x) = x * x * x := by ac_rfl
      rw [a1, a2]
    have h2 : x * x * (x + 1) * (x - 1) = x * x * x * x - x * x := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_one, Int.add_mul]
      omega
    have h3 : 2 * (x * (x + 1)) = 2 * (x * x) + 2 * x := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
    have h4 : (x - 1) * x * (x + 1) * (x + 2) =
        x * x * x * x + 2 * (x * x * x) - x * x - 2 * x := by
      have b1 : (x - 1) * x * (x + 1) = x * x * x - x := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
        omega
      rw [b1, Int.sub_mul, Int.mul_add, Int.mul_add]
      have b2 : x * x * x * 2 = 2 * (x * x * x) := by ac_rfl
      have b3 : x * 2 = 2 * x := by ac_rfl
      omega
    rw [h1, h2, h3, h4]
    omega
  exact hpoly (r : Int)

end ShiftedTuranLP

/-
  VmfSharpLSI.Basic
  Pure-Init constructive algebraic core (zero Mathlib, zero sorry, zero native_decide).
-/

namespace VmfSharpLSI

/-- Exact rational arithmetic with positive denominator, constructive over Int/Nat. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : den > 0
deriving Repr

def RatQ.ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatQ.sub (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatQ.neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def RatQ.lt (a b : RatQ) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

/-- Reduce a RatQ by gcd to keep exact numerators/denominators compact. -/
def RatQ.norm (a : RatQ) : RatQ :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : g > 0 then
    ⟨a.num / Int.ofNat g, a.den / g, Nat.div_pos (Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else a

def RatQ.pow (a : RatQ) : Nat → RatQ
  | 0 => RatQ.ofInt 1
  | n + 1 => (RatQ.mul a (RatQ.pow a n)).norm

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos : ∀ n : Nat, factNat n > 0
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

/-- Exact AM-GM on integers: 2 * a * b <= a^2 + b^2. -/
theorem am_gm_int (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  rw [hexp, ← Int.mul_assoc 2 a b] at h
  exact Int.le_of_sub_nonneg h

/-- Theorem 1(i) algebraic core: exact cancellation of quadratic gradient terms in -2 L_h g* for g*(sigma) = exp(-h . sigma). -/
theorem antipodal_el_cancellation (N k s1 gradSq : Int) :
    -2 * ((k * (N - 1) * s1 + k * k * gradSq) - k * k * gradSq) = (N - 1) * (-2 * k * s1) := by
  have h1 : (k * (N - 1) * s1 + k * k * gradSq) - k * k * gradSq = k * (N - 1) * s1 :=
    Int.add_sub_cancel (k * (N - 1) * s1) (k * k * gradSq)
  rw [h1]
  calc -2 * (k * (N - 1) * s1)
      = (-2 * k) * (N - 1) * s1 := by rw [← Int.mul_assoc, ← Int.mul_assoc]
    _ = ((N - 1) * (-2 * k)) * s1 := by rw [Int.mul_comm (-2 * k) (N - 1)]
    _ = (N - 1) * (-2 * k * s1) := by rw [Int.mul_assoc]

/-- Theorem 4 algebraic core: exact Gamma_2 - (N-1)|nabla phi|^2 integrand reduction and IBP cancellation at phi* = -2 k sigma_1. -/
theorem integrated_gamma2_cancellation (N s2 : Int) :
    ((N - 1) * s2 + (N - 2) * (1 - s2) - (N - 1) * (1 - s2)) + (1 - N * s2) = 0 := by
  rw [Int.mul_sub (N - 2) 1 s2, Int.mul_sub (N - 1) 1 s2, Int.mul_one, Int.mul_one]
  rw [Int.sub_mul N 1 s2, Int.sub_mul N 2 s2, Int.one_mul]
  omega

/-- Theorem 1(ii) Step 1 algebraic core: mode-reduction G'(s) numerator factorization.
    If k * sin^2(s) >= (N - 2) * cos(s) >= 0, then k^2 * sin^4(s) - (N - 2)^2 * cos^2(s) >= 0. -/
theorem mode_reduction_deriv_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    0 ≤ a * a - b * b := by
  have hfac : a * a - b * b = (a - b) * (a + b) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  rw [hfac]
  exact Int.mul_nonneg (Int.sub_nonneg.mpr hab) (Int.add_nonneg ha hb)

/-- Lemma A (2-line miracle) algebraic identities cleared of denominators. -/
theorem lemma_a_deriv_identity (su sv cu cv : Int) :
    -(sv * (cu * cu) * su) + (su * su) * (cv * cv) = su * (su * (cv * cv) - sv * (cu * cu)) := by
  rw [Int.mul_sub]
  have h1 : su * (su * (cv * cv)) = (su * su) * (cv * cv) := (Int.mul_assoc su su (cv * cv)).symm
  have h2 : su * (sv * (cu * cu)) = sv * (cu * cu) * su := Int.mul_comm su (sv * (cu * cu))
  rw [h1, h2]
  omega

theorem lemma_a_diag_identity (sv cv v : Int) :
    sv + (sv - v * cv) - v * cv = 2 * (sv - v * cv) := by
  omega

end VmfSharpLSI

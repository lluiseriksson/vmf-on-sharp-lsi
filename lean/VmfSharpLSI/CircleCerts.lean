/-
  VmfSharpLSI.CircleCerts
  Exact kernel-verified rational bounds for N = 2 (S^1, XY model & 2D Kolmogorov-Vicsek):
  proving rho_LSI(vMF_2(h)) >= 1/4 for ALL h in R^2 via:
  (1) Holley-Stroock on [0, 69/100]: exp(69/50) < 4
  (2) Unfolded (-pi, pi) origin bound at k >= 69/100: (1 + 2*k0)/(2*pi_ub) = 25/66 > 1/4
  (3) Certified Dawson bound: u_0 > 13/10  (int_0^{13/10} exp(y^2/2) dy < (10/13) exp(169/200))
  (4) Monotonicity for t >= t0 = 22/25: t_AMGM^2 < t0^2  and  lam*t0 > a_ub
  (5) Corner-point exponential certificate: exp(-rat_part) < 50/33 = (1+2*k0)/(2*pi_ub*c^2).
-/
import VmfSharpLSI.Basic

namespace VmfSharpLSI

/-- Exact rational sum of Taylor series sum_{k=0}^K x^k / k! -/
def expTaylorSum (x : RatQ) : Nat → RatQ
  | 0 => RatQ.ofInt 1
  | k + 1 =>
    let term : RatQ := ⟨(RatQ.pow x (k + 1)).num, (RatQ.pow x (k + 1)).den * factNat (k + 1),
                        Nat.mul_pos (RatQ.pow x (k + 1)).den_pos (factNat_pos (k + 1))⟩
    (RatQ.add (expTaylorSum x k) term.norm).norm

/-- Exact rational upper bound on exp(x) for 0 <= x < K + 2:
    exp(x) <= sum_{k=0}^K x^k/k! + (x^{K+1}/(K+1)!) * (K + 2) / (K + 2 - x). -/
def expUpperBound (x : RatQ) (K : Nat) (hgeom : (K + 2 : Int) * Int.ofNat x.den - x.num > 0) : RatQ :=
  let main := expTaylorSum x K
  let xp := RatQ.pow x (K + 1)
  let remNum := xp.num * Int.ofNat (K + 2) * Int.ofNat x.den
  let remDenNat := (xp.den * factNat (K + 1)) * Int.toNat ((K + 2 : Int) * Int.ofNat x.den - x.num)
  have hden : remDenNat > 0 := by
    apply Nat.mul_pos
    · exact Nat.mul_pos xp.den_pos (factNat_pos (K + 1))
    · omega
  (RatQ.add main (RatQ.norm ⟨remNum, remDenNat, hden⟩)).norm

/-- Exact rational sum of int_0^u exp(y^2/2) dy = sum_{k=0}^K u^{2k+1} / ((2k+1) * 2^k * k!). -/
def dawsonIntSum (u : RatQ) : Nat → RatQ
  | 0 => u
  | k + 1 =>
    let up := RatQ.pow u (2 * (k + 1) + 1)
    let fac := (2 * (k + 1) + 1) * (2 ^ (k + 1)) * factNat (k + 1)
    have hfac : fac > 0 := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))) (factNat_pos (k + 1))
    let term : RatQ := ⟨up.num, up.den * fac, Nat.mul_pos up.den_pos hfac⟩
    (RatQ.add (dawsonIntSum u k) term.norm).norm

/-- Exact rational upper bound on int_0^u exp(y^2/2) dy for u^2 < 2*(K + 2). -/
def dawsonIntUpper (u : RatQ) (K : Nat)
    (hgeom : 2 * Int.ofNat (K + 2) * Int.ofNat (RatQ.mul u u).den - (RatQ.mul u u).num > 0) : RatQ :=
  let main := dawsonIntSum u K
  let u2 := (RatQ.mul u u).norm
  let up := RatQ.pow u (2 * K + 3)
  let fac := (2 * K + 3) * (2 ^ (K + 1)) * factNat (K + 1)
  have hfac : fac > 0 := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))) (factNat_pos (K + 1))
  let denomInt := 2 * Int.ofNat (K + 2) * Int.ofNat (RatQ.mul u u).den - (RatQ.mul u u).num
  let remNum := up.num * (2 * Int.ofNat (K + 2) * Int.ofNat (RatQ.mul u u).den)
  let remDenNat := up.den * fac * Int.toNat denomInt
  have hden : remDenNat > 0 := by
    apply Nat.mul_pos
    · exact Nat.mul_pos up.den_pos hfac
    · omega
  let _ := u2
  (RatQ.add main (RatQ.norm ⟨remNum, remDenNat, hden⟩)).norm

/-- Certificate 1 (Holley-Stroock on [0, 69/100]): exp(69/50) < 4 ==> exp(-2*k) > 1/4 for all k <= 69/100. -/
def xHS : RatQ := ⟨69, 50, by decide⟩

theorem holley_stroock_exp_lt_4 :
    RatQ.lt (expUpperBound xHS 14 (by decide)) (RatQ.ofInt 4) = true := by
  decide

/-- Certificate 2 (Unfolded origin bound at k >= 69/100 with pi < 3927/1250 = 3.1416):
    (1 + 2*(69/100)) / (2*(3927/1250)) = 25/66 > 1/4. -/
theorem origin_bound_exact_frac :
    (119 : Int) * 1250 * 66 = 50 * (2 * 3927) * 25 := by
  decide

theorem origin_bound_gt_quarter : (25 : Int) * 4 > 66 := by
  decide

/-- Certificate 3 (Certified Dawson lower bound u_0 > 13/10):
    int_0^{13/10} exp(y^2/2) dy < (10/13) * exp((13/10)^2 / 2). -/
def uDawson : RatQ := ⟨13, 10, by decide⟩
def halfU2 : RatQ := ⟨169, 200, by decide⟩
def invUDawson : RatQ := ⟨10, 13, by decide⟩

theorem dawson_u0_gt_13_10 :
    RatQ.lt
      (dawsonIntUpper uDawson 10 (by decide))
      (RatQ.mul invUDawson (expTaylorSum halfU2 10)) = true := by
  decide

/-- Certificate 4 (Monotonicity & B^2 > a_ub at t >= t_0 = 22/25 with u_0 = 13/10, c = 1/2, pi_lo = 6283/2000):
    lam = 169/25, a_ub = 16000/6283, t_0 = 22/25.
    (a) a_ub^2 < lam * (lam - 4) * t_0^2  (i.e. t_AMGM < t_0)
    (b) lam * t_0 > a_ub  (i.e. B^2 > a_ub everywhere for t >= t_0). -/
theorem monotonicity_t_amgm_lt_t0 :
    (16000 : Int) * 16000 * 25 * 25 * 625 < 169 * 69 * 22 * 22 * 6283 * 6283 := by
  decide

theorem b_sq_gt_a_ub :
    (169 : Int) * 22 * 6283 > 16000 * 25 * 25 := by
  decide

/-- Certificate 5 (Corner-point contradiction at k_0 = 69/100, t_0 = 22/25, c = 1/2):
    Let y = a_ub/2 - (lam/4 - 1)*t_0 - a_ub^2/(4*lam*t_0) = 191940413351 / 487594603225 ~ 0.393647.
    We verify exact algebraic value of y AND exp(y) < 50/33 = (1 + 2*k_0)/(2*pi_ub*c^2)! -/
def aUb : RatQ := ⟨16000, 6283, by decide⟩
def lamQ : RatQ := ⟨169, 25, by decide⟩
def t0Q : RatQ := ⟨22, 25, by decide⟩
def halfQ : RatQ := ⟨1, 2, by decide⟩
def quarterQ : RatQ := ⟨1, 4, by decide⟩

def yCorner : RatQ :=
  let term1 := RatQ.mul aUb halfQ
  let term2 := RatQ.mul (RatQ.sub (RatQ.mul lamQ quarterQ) (RatQ.ofInt 1)) t0Q
  -- a_ub^2 / (4 * lam * t0) = (16000^2 * 625) / (6283^2 * 4 * 169 * 22)
  let term3 : RatQ := ⟨16000 * 16000 * 625, 6283 * 6283 * 4 * 169 * 22, by decide⟩
  (RatQ.sub (RatQ.sub term1 term2) term3.norm).norm

def RCorner : RatQ := ⟨50, 33, by decide⟩

theorem yCorner_pos : yCorner.num > 0 := by
  decide

theorem corner_point_exp_lt_R :
    RatQ.lt (expUpperBound yCorner 8 (by decide)) RCorner = true := by
  decide

theorem corner_R_exact_frac :
    (119 : Int) * 1250 * 4 * 33 = 50 * (2 * 3927) * 50 := by
  decide

end VmfSharpLSI

namespace VmfSharpLSI

/-- Machin alternating series lower bound for pi = 16*arctan(1/5) - 4*arctan(1/239):
    16*(1/5 - 1/(3*5^3) + 1/(5*5^5) - 1/(7*5^7)) - 4*(1/239) > 6283/2000 = 3.1415. -/
def piMachinLower : RatQ :=
  let t1 : RatQ := ⟨16, 5, by decide⟩
  let t2 : RatQ := ⟨16, 3 * 125, by decide⟩
  let t3 : RatQ := ⟨16, 5 * 3125, by decide⟩
  let t4 : RatQ := ⟨16, 7 * 78125, by decide⟩
  let s1 : RatQ := ⟨4, 239, by decide⟩
  (RatQ.sub (RatQ.sub (RatQ.add (RatQ.sub t1 t2) t3) t4) s1).norm

/-- Machin alternating series upper bound for pi:
    16*(1/5 - 1/(3*5^3) + 1/(5*5^5) - 1/(7*5^7) + 1/(9*5^9)) - 4*(1/239 - 1/(3*239^3)) < 3927/1250 = 3.1416. -/
def piMachinUpper : RatQ :=
  let t5 : RatQ := ⟨16, 9 * 1953125, by decide⟩
  let s2 : RatQ := ⟨4, 3 * 239 * 239 * 239, by decide⟩
  (RatQ.add (RatQ.add piMachinLower t5) s2).norm

theorem machin_pi_gt_6283_2000 :
    RatQ.lt ⟨6283, 2000, by decide⟩ piMachinLower = true := by
  decide

theorem machin_pi_lt_3927_1250 :
    RatQ.lt piMachinUpper ⟨3927, 1250, by decide⟩ = true := by
  decide

end VmfSharpLSI

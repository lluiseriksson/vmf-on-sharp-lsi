/-
  VmfSharpLSI.CircleCerts
  Exact kernel-verified rational bounds for N = 2 (S^1, XY model & 2D Kolmogorov-Vicsek):
  proving rho_LSI(vMF_2(h)) >= 1/4 for ALL h in R^2 via:
  (1) Holley-Stroock on [0, 69/100]: exp(69/50) < 4
  (2) Anchored Riccati I_0 bound for k >= 69/100:
        I_0(69/100) < 1123/1000, exp(69/50) > 397/100,
        C_0^2 = I_0(69/100)^2 * exp(-69/50) * (1 + 2*(69/100)) < 19/25
  (3) Unfolded (-pi, pi) origin bound at k >= 69/100:
        (1 + 2*k0) / (2 * pi_ub * (19/25)) = 625/1254 > 1/4
  (4) Certified Dawson bound: u_0 > 13/10  (int_0^{13/10} exp(y^2/2) dy < (10/13) exp(169/200))
  (5) Birnbaum (1942) true upper bound (a = 4) + 1-line dichotomy t > 4*k - 1 >= 44/25 = t_0:
        lam * t_0 = 7436/625 > 4  and  t_AMGM^2 = 16 / (lam*(lam - 4)) < t_0^2
  (6) Corner-point exponential certificate at (k_0, t_0) = (69/100, 44/25):
        y_corner = 2 - (lam/4 - 1)*t_0 - 4/(lam*t_0) = 522144/1161875 > 0
        exp(y_corner) < 1250/627 = (1 + 2*k_0) / (2 * pi_ub * (19/25) * c^2).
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

/-- Exact rational sum of I_0(x) = sum_{k=0}^K (x^2/4)^k / (k!)^2, given z = x^2/4. -/
def i0SeriesSum (z : RatQ) : Nat → RatQ
  | 0 => RatQ.ofInt 1
  | k + 1 =>
    let zp := RatQ.pow z (k + 1)
    let f2 := factNat (k + 1) * factNat (k + 1)
    have hf2 : f2 > 0 := Nat.mul_pos (factNat_pos (k + 1)) (factNat_pos (k + 1))
    let term : RatQ := ⟨zp.num, zp.den * f2, Nat.mul_pos zp.den_pos hf2⟩
    (RatQ.add (i0SeriesSum z k) term.norm).norm

/-- Exact rational upper bound on I_0(x) for z = x^2/4 < (K + 2)^2:
    I_0(x) <= sum_{k=0}^K z^k/(k!)^2 + (z^{K+1}/((K+1)!)^2) / (1 - z/(K+2)^2). -/
def i0UpperBound (z : RatQ) (K : Nat)
    (hgeom : Int.ofNat ((K + 2) * (K + 2)) * Int.ofNat z.den - z.num > 0) : RatQ :=
  let main := i0SeriesSum z K
  let zp := RatQ.pow z (K + 1)
  let f2 := factNat (K + 1) * factNat (K + 1)
  have hf2 : f2 > 0 := Nat.mul_pos (factNat_pos (K + 1)) (factNat_pos (K + 1))
  let denomInt := Int.ofNat ((K + 2) * (K + 2)) * Int.ofNat z.den - z.num
  let remNum := zp.num * Int.ofNat ((K + 2) * (K + 2)) * Int.ofNat z.den
  let remDenNat := zp.den * f2 * Int.toNat denomInt
  have hden : remDenNat > 0 := by
    apply Nat.mul_pos
    · exact Nat.mul_pos zp.den_pos hf2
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
  (RatQ.add main (RatQ.norm ⟨remNum, remDenNat, hden⟩)).norm

/-- Certificate 1 (Holley-Stroock on [0, 69/100]): exp(69/50) < 4 ==> exp(-2*k) > 1/4 for all k <= 69/100. -/
def xHS : RatQ := ⟨69, 50, by decide⟩

theorem holley_stroock_exp_lt_4 :
    RatQ.lt (expUpperBound xHS 14 (by decide)) (RatQ.ofInt 4) = true := by
  decide

/-- Certificate 2 (Anchored Riccati I_0 bound at k_0 = 69/100):
    (a) I_0(69/100) < 1123/1000   (z = (69/200)^2 = 4761/40000)
    (b) exp(69/50) > 397/100      (positive partial sum K = 9)
    (c) C_0^2 = I_0(69/100)^2 * exp(-69/50) * (1 + 2*(69/100)) < (1123/1000)^2 * (100/397) * (119/50) < 19/25. -/
def zI0Anchor : RatQ := ⟨4761, 40000, by decide⟩

theorem i0_anchor_lt_1123_1000 :
    RatQ.lt (i0UpperBound zI0Anchor 6 (by decide)) ⟨1123, 1000, by decide⟩ = true := by
  decide

theorem exp_hs_gt_397_100 :
    RatQ.lt ⟨397, 100, by decide⟩ (expTaylorSum xHS 9) = true := by
  decide

theorem c0_sq_lt_19_25 :
    (1123 : Int) * 1123 * 100 * 119 * 25 < 1000 * 1000 * 397 * 50 * 19 := by
  decide

/-- Certificate 3 (Unfolded origin bound at k >= 69/100 with pi < 3927/1250 and C_0^2 < 19/25):
    (1 + 2*(69/100)) / (2 * (3927/1250) * (19/25)) = 625/1254 > 1/4. -/
theorem origin_bound_exact_frac :
    (119 : Int) * 1250 * 25 * 1254 = 50 * (2 * 3927 * 19) * 625 := by
  decide

theorem origin_bound_gt_quarter : (625 : Int) * 4 > 1254 := by
  decide

/-- Certificate 4 (Certified Dawson lower bound u_0 > 13/10):
    int_0^{13/10} exp(y^2/2) dy < (10/13) * exp((13/10)^2 / 2). -/
def uDawson : RatQ := ⟨13, 10, by decide⟩
def halfU2 : RatQ := ⟨169, 200, by decide⟩
def invUDawson : RatQ := ⟨10, 13, by decide⟩

theorem dawson_u0_gt_13_10 :
    RatQ.lt
      (dawsonIntUpper uDawson 10 (by decide))
      (RatQ.mul invUDawson (expTaylorSum halfU2 10)) = true := by
  decide

/-- Certificate 5 (Birnbaum a = 4 monotonicity & B^2 > 4 at t >= t_0 = 4*k_0 - 1 = 44/25):
    lam = (u_0 / c)^2 = 169/25, a = 4, t_0 = 44/25.
    (a) a^2 = 16 < lam * (lam - 4) * t_0^2  (i.e. t_AMGM < t_0)
    (b) lam * t_0 = 7436/625 > 4  (i.e. B^2 > a everywhere for t >= t_0). -/
theorem monotonicity_t_amgm_lt_t0 :
    (16 : Int) * 25 * 25 * 625 < 169 * 69 * 44 * 44 := by
  decide

theorem b_sq_gt_four :
    (169 : Int) * 44 > 4 * 25 * 25 := by
  decide

/-- Certificate 6 (Corner-point contradiction at k_0 = 69/100, t_0 = 44/25, c = 1/2, a = 4):
    y_corner = 2 - (lam/4 - 1)*t_0 - 4/(lam*t_0) = 522144/1161875 ~ 0.449398.
    R_corner = (1 + 2*k_0) / (2 * pi_ub * (19/25) * c^2) = 1250/627 ~ 1.993620.
    We verify exact rational value of y_corner > 0 AND exp(y_corner) < 1250/627! -/
def lamQ : RatQ := ⟨169, 25, by decide⟩
def t0Q : RatQ := ⟨44, 25, by decide⟩
def quarterQ : RatQ := ⟨1, 4, by decide⟩

def yCorner : RatQ :=
  let term1 := RatQ.ofInt 2
  let term2 := RatQ.mul (RatQ.sub (RatQ.mul lamQ quarterQ) (RatQ.ofInt 1)) t0Q
  -- 4 / (lam * t0) = (4 * 625) / (169 * 44) = 625 / 1859
  let term3 : RatQ := ⟨625, 1859, by decide⟩
  (RatQ.sub (RatQ.sub term1 term2) term3).norm

def RCorner : RatQ := ⟨1250, 627, by decide⟩

theorem yCorner_exact :
    yCorner.num * 1161875 = 522144 * Int.ofNat yCorner.den := by
  decide

theorem yCorner_pos : yCorner.num > 0 := by
  decide

theorem corner_point_exp_lt_R :
    RatQ.lt (expUpperBound yCorner 8 (by decide)) RCorner = true := by
  decide

theorem corner_R_exact_frac :
    (119 : Int) * 1250 * 25 * 4 * 627 = 50 * (2 * 3927 * 19) * 1250 := by
  decide

/-- Machin alternating series bracket for pi = 16*arctan(1/5) - 4*arctan(1/239):
    6283/2000 < pi < 3927/1250. -/
def piMachinLower : RatQ :=
  let t1 : RatQ := ⟨16, 5, by decide⟩
  let t2 : RatQ := ⟨16, 3 * 125, by decide⟩
  let t3 : RatQ := ⟨16, 5 * 3125, by decide⟩
  let t4 : RatQ := ⟨16, 7 * 78125, by decide⟩
  let s1 : RatQ := ⟨4, 239, by decide⟩
  (RatQ.sub (RatQ.sub (RatQ.add (RatQ.sub t1 t2) t3) t4) s1).norm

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

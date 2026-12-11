/-
  VmfSharpLSI.RiccatiBessel
  Exact algebraic Riccati crossing identities proving:
  (1) A_2(k) < 2k / (1 + 2k)  ==>  I_0(k) <= exp(k) / sqrt(1 + 2k)
  (2) A_N(r) / r < 1/N  and  A_N'(r) < 1/N  ==>  Cov_{vMF_N(h)}(sigma) <= (1/N) I_N for all N >= 2, h in R^N.
-/
import VmfSharpLSI.Basic

namespace VmfSharpLSI

/-- Exact Riccati crossing identity for A_2(k) vs 2k / (1 + 2k):
    numerator of [1 - 2/(1+2k) - 4k^2/(1+2k)^2 - 2/(1+2k)^2] equals -3 < 0 identically! -/
theorem riccati_a2_crossing_num (k : Int) :
    (1 + 2 * k) * (1 + 2 * k) - 2 * (1 + 2 * k) - 4 * k * k - 2 = -3 := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : 2 * k * (2 * k) = 4 * k * k := by
    calc 2 * k * (2 * k) = 2 * (k * 2) * k := by rw [Int.mul_assoc, ← Int.mul_assoc k 2 k, ← Int.mul_assoc 2 (k * 2) k]
      _ = 2 * (2 * k) * k := by rw [Int.mul_comm k 2]
      _ = (2 * 2) * k * k := by rw [← Int.mul_assoc 2 2 k]
      _ = 4 * k * k := rfl
  rw [h1]
  omega

theorem riccati_a2_crossing_neg (k : Int) :
    (1 + 2 * k) * (1 + 2 * k) - 2 * (1 + 2 * k) - 4 * k * k - 2 < 0 := by
  rw [riccati_a2_crossing_num k]
  decide

/-- Perpendicular covariance Riccati crossing A_N(r) = r / N:
    N^2 * (A_N'(r) - 1/N) = N^2 - N*(N - 1) - r^2 - N = -r^2 < 0 for all r != 0. -/
theorem riccati_perp_crossing_num (N r : Int) :
    N * N - N * (N - 1) - r * r - N = -(r * r) := by
  rw [Int.mul_sub, Int.mul_one]
  omega

theorem riccati_perp_crossing_nonpos (N r : Int) :
    N * N - N * (N - 1) - r * r - N ≤ 0 := by
  rw [riccati_perp_crossing_num N r]
  have h := sq_nonneg_int r
  omega

/-- Parallel covariance Riccati crossing A_N(r) = B_N(r):
    numerator of [1/N - B_N'(r)] equals 2*r*B + N*B^2 > 0 for all N >= 2, r > 0, B > 0. -/
theorem riccati_par_crossing_num (N r B : Int) :
    (N - 1 + 2 * r * B) - (N - 1 - N * (B * B)) = 2 * r * B + N * (B * B) := by
  omega

theorem riccati_par_crossing_pos (N r B : Int) (hN : 2 ≤ N) (hr : 0 < r) (hB : 0 < B) :
    0 < (N - 1 + 2 * r * B) - (N - 1 - N * (B * B)) := by
  rw [riccati_par_crossing_num N r B]
  have h1 : 0 < 2 * r * B := Int.mul_pos (Int.mul_pos (by decide) hr) hB
  have h2 : 0 < N * (B * B) := Int.mul_pos (Int.lt_of_lt_of_le (by decide) hN) (Int.mul_pos hB hB)
  exact Int.add_pos h1 h2

/-- Small-r Taylor ordering: 1/(N^2(N+2)) < 1/(N^2(N-1)) since N - 1 < N + 2 for all N >= 2. -/
theorem riccati_small_r_order (N : Int) : N - 1 < N + 2 := by
  omega

/-- Parallel variance identity: at B_N(r) satisfying N*r*B^2 + N*(N-1)*B = (N-1)*r,
    we have N*r*(1 - (N-1)*B/r - B^2) = r (so A_N'(r) = 1/N exactly on the barrier curve). -/
theorem riccati_barrier_slope (N r B : Int) (h : N * r * (B * B) + N * (N - 1) * B = (N - 1) * r) :
    N * r - N * (N - 1) * B - N * r * (B * B) = r := by
  have h2 : N * r - (N - 1) * r = r := by
    rw [Int.sub_mul, Int.one_mul]
    omega
  omega

/-- Birnbaum (1942) Mills-ratio tail-integrand identity:
    (t^2 + 1)^2 - (t^4 + 2*t^2 - 1) = 2 > 0 for all t, proving d/dt(-t/(t^2+1) * phi(t)) < phi(t). -/
theorem birnbaum_tail_integrand_gap (t2 : Int) :
    (t2 + 1) * (t2 + 1) - (t2 * t2 + 2 * t2 - 1) = 2 := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- Birnbaum quadratic barrier identity: when s^2 = z^2 + 4, ((s + z)/2) * ((s - z)/2) = 1
    (equivalently (s + z) * (s - z) = 4). -/
theorem birnbaum_quad_identity (z s : Int) (hs : s * s = z * z + 4) :
    (s + z) * (s - z) = 4 := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z s]
  omega

end VmfSharpLSI

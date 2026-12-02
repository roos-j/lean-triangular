module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- The finite rectangular Schur test for the Euclidean operator norm. -/
theorem l2_opNorm_le_sqrt_row_mul_col {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ r)
    (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Real.sqrt (r*c) := by
  classical
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖toEuclideanLin A x‖ ≤ _
  have row (i : ι) : ‖(toEuclideanLin A x) i‖^2 ≤ r * ∑ j, ‖A i j‖ * ‖x j‖^2 := by
    change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
    calc
      _ ≤ (∑ j, ‖A i j‖ * ‖x j‖)^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [norm_mul] using norm_sum_le (univ : Finset κ) (fun j => A i j * x j)
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖x j‖^2 :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun j _ => norm_nonneg _)
          (fun j _ => by positivity) (fun j _ => by apply le_of_eq; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow _) (by positivity)
  have hsq : ‖toEuclideanLin A x‖^2 ≤ (Real.sqrt (r*c) * ‖x‖)^2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hr hc), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ i, r * ∑ j, ‖A i j‖ * ‖x j‖^2 := sum_le_sum fun i _ => row i
      _ = r * ∑ j, (∑ i, ‖A i j‖) * ‖x j‖^2 := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
      _ ≤ r * ∑ j, c * ‖x j‖^2 := by
        gcongr with j
        exact hcol j
      _ = _ := by rw [← mul_sum, mul_assoc]
  exact le_of_sq_le_sq hsq (by positivity)

end Matrix

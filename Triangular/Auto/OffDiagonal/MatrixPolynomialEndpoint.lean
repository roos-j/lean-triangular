module

public import Triangular.Auto.OffDiagonal.PolynomialEndpoint
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

public section

open MeasureTheory
open scoped Polynomial

namespace Matrix

/-- The scalar polynomial endpoint inequality summed over a rectangular array,
with the squared Frobenius norm on both sides and no dependence on the dimensions. -/
theorem trace_eval_zero_le_integral {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℕ) (p : Matrix ι κ ℝ[X]) (hp : ∀ i j, (p i j).natDegree ≤ n) :
    let Q := fun t : ℝ => p.map (Polynomial.eval t)
    ((Q 0)ᵀ * Q 0).trace ≤ ((n : ℝ)+1)^2 * ∫ t in (0:ℝ)..1, ((Q t)ᵀ * Q t).trace := by
  intro Q
  have expan t : ((Q t)ᵀ * Q t).trace = ∑ j, ∑ i, (p i j).eval t ^ 2 := by
    simp [Q, trace, diag_apply, Matrix.mul_apply, sq]
  have hi (i j) : IntervalIntegrable (fun t : ℝ => (p i j).eval t ^ 2) volume 0 1 :=
    ((p i j).continuous.pow 2).intervalIntegrable ..
  have hs j : IntervalIntegrable (fun t : ℝ => ∑ i, (p i j).eval t ^ 2) volume 0 1 :=
    (continuous_finsetSum _ (fun i _ => (p i j).continuous.pow 2)).intervalIntegrable ..
  simp only [expan, intervalIntegral.integral_finsetSum (fun j _ => hs j),
    intervalIntegral.integral_finsetSum (fun i _ => hi i _), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    Polynomial.eval_zero_sq_le_integral_sq n (p i j) (hp i j)

end Matrix

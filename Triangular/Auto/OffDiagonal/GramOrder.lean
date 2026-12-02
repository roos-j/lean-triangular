module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

public section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- Squared Euclidean operator norm bounds the rectangular domain Gram in Loewner order. -/
theorem transpose_mul_le_opNorm_sq (J : Matrix ι κ ℝ) : Jᵀ*J ≤ ‖J‖^2 • 1 := by
  cases isEmpty_or_nonempty κ with
  | inl h => exact (Subsingleton.elim _ _).le
  | inr h =>
    have herm := (isHermitian_conjTranspose_mul_self J).isSelfAdjoint
    rw [← Algebra.algebraMap_eq_smul_one, ← conjTranspose_eq_transpose_of_trivial J]
    apply le_algebraMap_of_spectrum_le _ herm
    intro x hx
    exact (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans_eq (by
      rw [l2_opNorm_conjTranspose_mul_self,sq]))

theorem mul_transpose_le_opNorm_sq (J : Matrix ι κ ℝ) : J*Jᵀ ≤ ‖J‖^2 • 1 := by
  simpa only [← conjTranspose_eq_transpose_of_trivial,conjTranspose_conjTranspose,
    l2_opNorm_conjTranspose] using transpose_mul_le_opNorm_sq Jᵀ

end Matrix

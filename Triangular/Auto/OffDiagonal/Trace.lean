module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

public section

open scoped Matrix BigOperators

namespace TimeFrequency.DyadicTriangularHilbert

variable {I₀ I₁ I₂ R : Type*} [Fintype I₀] [Fintype I₁] [Fintype I₂]
  [DecidableEq I₀] [DecidableEq I₁] [DecidableEq I₂] [CommRing R]

/-- Expansion of the signed cyclic trace in the atom bases. The middle edge is
transposed to put its two kernel arguments in increasing coordinate order. -/
theorem trace_triangle (d₀ : I₀ → R) (d₁ : I₁ → R) (d₂ : I₂ → R)
    (W₀ : Matrix I₁ I₂ R) (W₁ : Matrix I₀ I₂ R) (W₂ : Matrix I₀ I₁ R) :
    (Matrix.diagonal d₀ * W₂ * Matrix.diagonal d₁ * W₀ * Matrix.diagonal d₂ * W₁ᵀ).trace =
      ∑ i, ∑ j, ∑ k, d₀ i * d₁ j * d₂ k * W₀ j k * W₁ i k * W₂ i j := by
  simp only [Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

end TimeFrequency.DyadicTriangularHilbert

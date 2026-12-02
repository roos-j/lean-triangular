module

public import Triangular.Auto.OffDiagonal.TraceCompression
public import Triangular.Auto.OffDiagonal.MixedCurvature
import Mathlib.Tactic

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- Coordinate projection onto the accepted rows or columns of an edge. -/
def maskProjection (s : Finset ι) : Matrix ι ι ℝ := diagonal fun i => if i ∈ s then 1 else 0

omit [Fintype ι] in
theorem maskProjection_hermitian (s : Finset ι) : (maskProjection s).IsHermitian :=
  isHermitian_diagonal _

theorem maskProjection_sq (s : Finset ι) : maskProjection s * maskProjection s = maskProjection s := by
  unfold maskProjection
  rw [diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem maskProjection_apply (s : Finset ι) (t : Finset κ) (J : Matrix ι κ ℝ) (i : ι) (j : κ) :
    (maskProjection s * J * maskProjection t) i j = if i ∈ s ∧ j ∈ t then J i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;>
    simp [maskProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]

/-- Changing the row and column masks of one edge of a row star costs at most
the Lipschitz constant times the sum of the squared discarded entries. -/
theorem rowStar_mask_loss (s : Finset ι) (t : Finset κ) (J : Matrix ι κ ℝ) (V : Matrix ι ν ℝ)
    (hv : maskProjection s * V = V) {M L : ℝ} (hM : 0 ≤ M)
    (hdom : (fromCols J V)ᵀ * fromCols J V ≤ M • 1)
    (hran : fromCols J V * (fromCols J V)ᵀ ≤ M • 1) (f : ℝ → ℝ) (h₀ : f 0 = 0)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ M → 0 ≤ f y - f x ∧ f y - f x ≤ L * (y-x)) :
    let J' := maskProjection s * J * maskProjection t
    let loss := rowEnergy f (fromCols J V) - rowEnergy f (fromCols J' V)
    0 ≤ loss ∧ loss ≤ L * (∑ j, ∑ i, if i ∈ s ∧ j ∈ t then 0 else J i j ^ 2) := by
  intro J' loss
  let R := fromCols J V
  let Q := fromBlocks (maskProjection t) 0 0 (1 : Matrix ν ν ℝ)
  let P := maskProjection s
  have hQ : Q.IsHermitian := (maskProjection_hermitian t).fromBlocks (by simp) isHermitian_one
  have pQ : Q*Q = Q := by simp [Q, fromBlocks_multiply, maskProjection_sq]
  have hT : P * R * Q = fromCols J' V := by
    simp [R,Q,P,J',mul_fromCols,fromCols_mul_fromBlocks,hv]
  have hdiff : R - fromCols J' V = fromCols (J-J') 0 := by
    ext i (j|j) <;> simp [R]
  have mass : ((R-fromCols J' V)ᵀ * (R-fromCols J' V)).trace =
      ∑ j, ∑ i, if i ∈ s ∧ j ∈ t then 0 else J i j ^ 2 := by
    rw [hdiff, trace_mul_comm, transpose_fromCols, fromCols_mul_fromRows]
    simp only [transpose_zero, Matrix.zero_mul, add_zero, trace_mul_comm (J-J')]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ s ∧ j ∈ t <;> simp [J', maskProjection_apply, h, sq]
  have h := trace_cfc_gram_compression R P Q (maskProjection_hermitian s) (maskProjection_sq s)
    hQ pQ hM hdom hran f h₀ hf
  dsimp only at h
  rw [hT, mass] at h
  exact h

end TimeFrequency.DyadicTriangularHilbert

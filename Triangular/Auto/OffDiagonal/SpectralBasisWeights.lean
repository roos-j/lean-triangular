module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace Matrix

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real orthogonal diagonalization with freely indexed eigenvalues. -/
structure RealSpectralBasis (A : Matrix ι ι ℝ) where
  basis : Matrix ι ι ℝ
  values : ι → ℝ
  orthogonal : basis * basisᵀ = 1
  diagonalizes : A = basis * diagonal values * basisᵀ

namespace RealSpectralBasis
variable {A B : Matrix ι ι ℝ}

theorem transpose_mul_basis (P : RealSpectralBasis A) : P.basisᵀ * P.basis = 1 :=
  mul_eq_one_comm.mp P.orthogonal

/-- Reweighting the eigenspaces is independent of basis within repeated eigenvalues. -/
theorem reweight_eq (P Q : RealSpectralBasis A) (f : ℝ → ℝ) :
    P.basis * diagonal (f ∘ P.values) * P.basisᵀ =
      Q.basis * diagonal (f ∘ Q.values) * Q.basisᵀ := by
  let V := P.basisᵀ * Q.basis
  have intertwine : diagonal P.values * V = V * diagonal Q.values := by
    have h := congrArg (fun T => P.basisᵀ * T * Q.basis) (P.diagonalizes.symm.trans Q.diagonalizes)
    calc
      _ = (P.basisᵀ * P.basis) * diagonal P.values * (P.basisᵀ * Q.basis) := by
        rw [P.transpose_mul_basis,Matrix.one_mul]
      _ = P.basisᵀ * Q.basis * diagonal Q.values * (Q.basisᵀ * Q.basis) := by
        simpa only [Matrix.mul_assoc] using h
      _ = _ := by rw [Q.transpose_mul_basis,Matrix.mul_one]
  have hi : diagonal (f ∘ P.values) * V = V * diagonal (f ∘ Q.values) := by
    ext i j
    have h := congrArg (fun T : Matrix ι ι ℝ => T i j) intertwine
    simp only [diagonal_mul,mul_diagonal] at h ⊢
    by_cases h₀ : V i j = 0
    · simp [h₀]
    have he : P.values i = Q.values j := by
      apply mul_right_cancel₀ h₀
      rw [mul_comm (Q.values j)]
      exact h
    simp only [Function.comp_apply,he,mul_comm]
  have h := congrArg (fun T => P.basis * T * Q.basisᵀ) hi
  calc
    _ = P.basis * diagonal (f ∘ P.values) * P.basisᵀ * (Q.basis * Q.basisᵀ) := by rw [Q.orthogonal,Matrix.mul_one]
    _ = (P.basis * P.basisᵀ) * Q.basis * diagonal (f ∘ Q.values) * Q.basisᵀ := by
      simpa only [V,Matrix.mul_assoc] using h
    _ = _ := by rw [P.orthogonal,Matrix.one_mul]

private theorem weighted_column (P : RealSpectralBasis A) (X : Matrix ι ι ℝ) (j : ι) (f : ℝ → ℝ) :
    ∑ i, f (P.values i) * ((P.basisᵀ * X) i j)^2 =
      (Xᵀ * (P.basis * diagonal (f ∘ P.values) * P.basisᵀ) * X) j j := by
  let M := P.basisᵀ * X
  rw [show Xᵀ * (P.basis * diagonal (f ∘ P.values) * P.basisᵀ) * X =
      Mᵀ * (diagonal (f ∘ P.values) * M) by simp only [M,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.diagonal_mul,Matrix.transpose_apply,Function.comp_apply,M]
  ring

private theorem weighted_rows_eq (P P' : RealSpectralBasis A) (X : Matrix ι ι ℝ)
    (v : ι → ℝ) (f : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, f (P.values i) (v j) * ((P.basisᵀ * X) i j)^2) =
    (∑ i, ∑ j, f (P'.values i) (v j) * ((P'.basisᵀ * X) i j)^2) := by
  rw [sum_comm,sum_comm (s := univ) (f := fun i j => f (P'.values i) (v j) * ((P'.basisᵀ * X) i j)^2)]
  refine sum_congr rfl fun j _ => ?_
  rw [P.weighted_column X j (fun x => f x (v j)),P'.weighted_column X j (fun x => f x (v j)),P.reweight_eq P']

/-- The squared entries of a matrix in two spectral bases may be weighted by an
arbitrary joint function of the two eigenvalues. The sum is basis independent. -/
theorem weighted_entries_eq (P P' : RealSpectralBasis A) (Q Q' : RealSpectralBasis B)
    (X : Matrix ι ι ℝ) (f : ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, f (P.values i) (Q.values j) * ((P.basisᵀ * X * Q.basis) i j)^2) =
    (∑ i, ∑ j, f (P'.values i) (Q'.values j) * ((P'.basisᵀ * X * Q'.basis) i j)^2) := by
  simp only [Matrix.mul_assoc]
  rw [weighted_rows_eq P P' (X * Q.basis) Q.values f]
  have entry (R : RealSpectralBasis B) (i j : ι) :
      (P'.basisᵀ * (X * R.basis)) i j = (R.basisᵀ * (Xᵀ * P'.basis)) j i := by
    change (P'.basisᵀ * (X * R.basis))ᵀ j i = _
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  simp only [entry]
  rw [sum_comm,sum_comm (s := univ) (f := fun i j => f (P'.values i) (Q'.values j) *
    ((Q'.basisᵀ * (Xᵀ * P'.basis)) j i)^2)]
  exact weighted_rows_eq Q Q' (Xᵀ * P'.basis) P'.values (fun y x => f x y)

end RealSpectralBasis
end Matrix

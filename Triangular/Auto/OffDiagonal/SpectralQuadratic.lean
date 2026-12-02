module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- In a diagonal basis the quadratic trace of a real symmetric perturbation
is a sum of its squared entries with product weights. -/
theorem trace_diagonal_quadratic (w : ι → ℝ) (U : Matrix ι ι ℝ) (hs : Uᵀ = U) :
    (diagonal w * U * diagonal w * U).trace =
      ∑ i, ∑ j, w i * w j * (U i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp [diagonal, Matrix.of_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := congrArg (fun M : Matrix ι ι ℝ => M i j) hs
  change U j i = U i j at he
  rw [he]
  ring

/-- Keep the block from the second summand to the first in an orthogonal
diagonalization of the positive weighting matrix. -/
theorem mixed_block_le_quadratic_trace (w : ι ⊕ κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E U : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hs : Uᵀ = U) :
    let W := E * diagonal w * Eᵀ
    let V := Eᵀ * U * E
    ∑ i, ∑ j, w (.inl i) * w (.inr j) * (V (.inl i) (.inr j))^2 ≤
      (W * U * W * U).trace := by
  intro W V
  have symm : Vᵀ = V := by simp [V, transpose_mul, hs, Matrix.mul_assoc]
  have cyc : (W * U * W * U).trace = (diagonal w * V * diagonal w * V).trace := by
    dsimp only [W, V]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm E]
    simp only [Matrix.mul_assoc]
  rw [cyc, trace_diagonal_quadratic _ _ symm, Fintype.sum_sum_type]
  have nn (i j) : 0 ≤ w i * w j * V i j ^ 2 := by positivity [hw i, hw j]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => nn ..))
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => nn ..)

/-- Formula for a shifted inverse in a prescribed real orthonormal eigenbasis. -/
theorem inv_add_smul_of_diagonalization {A E : Matrix ι ι ℝ} {z : ι → ℝ}
    (he : E * Eᵀ = 1) (he' : Eᵀ * E = 1) (hA : A = E * diagonal z * Eᵀ)
    (h c : ℝ) (hne : ∀ i, h + c * z i ≠ 0) :
    (h • 1 + c • A)⁻¹ = E * diagonal (fun i => (h + c*z i)⁻¹) * Eᵀ := by
  let v := fun i => h + c*z i
  have hD : diagonal v = h • (1 : Matrix ι ι ℝ) + c • diagonal z := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [v]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  have hid : diagonal v * diagonal (fun i => (v i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [v, hne]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  have hshift : h • 1 + c • A = E * diagonal v * Eᵀ := by
    rw [hD, hA, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, he]
  rw [hshift]
  apply inv_eq_right_inv
  change E * diagonal v * Eᵀ * (E * diagonal (fun i => (v i)⁻¹) * Eᵀ) = 1
  calc
    _ = E * (diagonal v * (Eᵀ * E) * diagonal (fun i => (v i)⁻¹)) * Eᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he', Matrix.mul_one, hid, Matrix.mul_one, he]

end Matrix

module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι κ 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕂]

/-- Spectral calculus acts separately on the blocks of a finite orthogonal direct sum. -/
theorem cfc_blockDiagonal_of_isHermitian (A : κ → Matrix ι ι 𝕂)
    (hA : ∀ k, (A k).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagonal A) = blockDiagonal (fun k => cfc f (A k)) := by
  have hB := isHermitian_blockDiagonal_iff.mpr hA
  let V (k : κ) : Matrix (ι × κ) ι 𝕂 := of fun p j =>
    if p.2 = k then (1 : Matrix ι ι 𝕂) p.1 j else 0
  have right (B : Matrix (ι × κ) (ι × κ) 𝕂) (k : κ) (p : ι × κ) (j : ι) :
      (B * V k) p j = B p (j,k) := by
    rw [Matrix.mul_apply]
    simp [V, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]
  have left (B : Matrix ι ι 𝕂) (k : κ) (p : ι × κ) (j : ι) :
      (V k * B) p j = if p.2 = k then B p.1 j else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : p.2 = k <;> simp [V, h, Matrix.one_apply, ite_mul]
  ext p ⟨j,k⟩
  have h := hB.cfc_mul_eq_mul_cfc (hA k) (V := V k) (by
    ext q i
    rw [right, left, blockDiagonal_apply]
    split_ifs with he
    · simp [he]
    · rfl) f
  by_cases he : p.2 = k <;> simpa only [right, left, blockDiagonal_apply, he, ite_true, ite_false] using
    congrArg (fun M => M p j) h

/-- A finite orthogonal sum of positive definite matrices is positive definite. -/
theorem posDef_blockDiagonal (A : κ → Matrix ι ι 𝕂) (hA : ∀ k, (A k).PosDef) :
    (blockDiagonal A).PosDef := by
  let S k := CFC.sqrt (A k)
  have fac (k) : (S k)ᴴ * S k = A k := by
    have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A k))).isHermitian
    rw [show (S k)ᴴ = S k from hs.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hA k).posSemidef.nonneg
  have ps := posSemidef_conjTranspose_mul_self (blockDiagonal S)
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul] at ps
  simp only [fac] at ps
  exact ps.posDef_iff_isUnit.mpr ((Pi.isUnit_iff.mpr fun k => (hA k).isUnit).map
    (blockDiagonalRingHom ι κ 𝕂))

/-- Spectral calculus on a direct sum with possibly different block sizes. -/
theorem cfc_fromBlocks_zero_zero {A : Matrix ι ι 𝕂} {B : Matrix κ κ 𝕂}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let I₁ := fromRows (1 : Matrix ι ι 𝕂) (0 : Matrix κ ι 𝕂)
  let I₂ := fromRows (0 : Matrix ι κ 𝕂) (1 : Matrix κ κ 𝕂)
  have h := hA.fromBlocks (show (0 : Matrix ι κ 𝕂)ᴴ = 0 by simp) hB
  have e₁ := h.cfc_mul_eq_mul_cfc hA (V := I₁) (by simp [I₁, fromBlocks_mul_fromRows, fromRows_mul]) f
  have e₂ := h.cfc_mul_eq_mul_cfc hB (V := I₂) (by simp [I₂, fromBlocks_mul_fromRows, fromRows_mul]) f
  have unit : fromCols I₁ I₂ = 1 := by rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  calc
    _ = cfc f (fromBlocks A 0 0 B) * fromCols I₁ I₂ := by rw [unit, Matrix.mul_one]
    _ = _ := by
      rw [mul_fromCols, e₁, e₂]
      simp [I₁, I₂, fromRows_mul, fromCols_fromRows_eq_fromBlocks]

end Matrix

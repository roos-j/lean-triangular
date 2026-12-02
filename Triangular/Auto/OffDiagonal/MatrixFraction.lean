module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

public section

namespace Matrix

/-- Exact remainder after linearizing the matrix fractional function at a trial
solution `Z`. Taking traces and averaging cancels the terms affine in `K,N`. -/
theorem fractional_sub_affine_eq {m n 𝕂 : Type*} [Field 𝕂] [StarRing 𝕂]
    [Fintype m] [DecidableEq m] [Fintype n]
    (K : Matrix m m 𝕂) (N Z : Matrix m n 𝕂) (hK : K.IsHermitian)
    (hu : IsUnit K.det) :
    Nᴴ * K⁻¹ * N - Nᴴ * Z - Zᴴ * N + Zᴴ * K * Z =
      (N - K * Z)ᴴ * K⁻¹ * (N - K * Z) := by
  simp only [conjTranspose_sub, conjTranspose_mul, hK.eq, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, K.nonsing_inv_mul_cancel_left _ hu,
    K.mul_nonsing_inv_cancel_left _ hu]
  abel

/-- The gap in the two-point subadditivity inequality for the matrix fractional
function is a sum of two residual squares in the inverse metrics. The common
trial solution solves the sum of the two normal equations. -/
theorem fractional_add_gap_eq {m n 𝕂 : Type*} [Field 𝕂] [StarRing 𝕂]
    [Fintype m] [DecidableEq m] [Fintype n]
    (A B : Matrix m m 𝕂) (X Y : Matrix m n 𝕂)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (uA : IsUnit A.det) (uB : IsUnit B.det) (u : IsUnit (A + B).det) :
    let Z := (A + B)⁻¹ * (X + Y)
    Xᴴ * A⁻¹ * X + Yᴴ * B⁻¹ * Y - (X + Y)ᴴ * Z =
      (X - A * Z)ᴴ * A⁻¹ * (X - A * Z) + (Y - B * Z)ᴴ * B⁻¹ * (Y - B * Z) := by
  intro Z
  have hz : (A + B) * Z = X + Y := (A + B).mul_nonsing_inv_cancel_left _ u
  have hc : Zᴴ * A * Z + Zᴴ * B * Z = Zᴴ * X + Zᴴ * Y := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_assoc, hz, Matrix.mul_add]
  rw [← fractional_sub_affine_eq A X Z hA uA, ← fractional_sub_affine_eq B Y Z hB uB,
    conjTranspose_add, Matrix.add_mul]
  abel_nf at hc ⊢
  grind only

end Matrix

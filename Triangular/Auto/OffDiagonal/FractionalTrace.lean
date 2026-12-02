module

public import Triangular.Auto.OffDiagonal.MatrixFraction
public import Mathlib.Analysis.Matrix.PosDef

public section

namespace Matrix

/-- Subadditivity of the real matrix fractional trace for rectangular numerators. -/
theorem trace_fractional_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A B : Matrix m m ℝ) (X Y : Matrix m n ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ((X + Y)ᵀ * ((A + B)⁻¹ * (X + Y))).trace ≤
      (Xᵀ * A⁻¹ * X).trace + (Yᵀ * B⁻¹ * Y).trace := by
  let Z := (A + B)⁻¹ * (X + Y)
  have gap := fractional_add_gap_eq A B X Y hA.isHermitian hB.isHermitian
    (isUnit_iff_ne_zero.mpr hA.det_pos.ne') (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
    (isUnit_iff_ne_zero.mpr (hA.add hB).det_pos.ne')
  have nonneg := (hA.inv.posSemidef.conjTranspose_mul_mul_same (X - A * Z)).add
    (hB.inv.posSemidef.conjTranspose_mul_mul_same (Y - B * Z))
  have h := nonneg.trace_nonneg
  rw [← gap, trace_sub, trace_add] at h
  exact sub_nonneg.mp h

end Matrix

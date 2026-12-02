module

import Triangular.Auto.OffDiagonal.MatrixFraction
public import TauCeti.Analysis.Matrix.Sqrt

public section

open scoped MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inversion reverses the positive definite order, including for real matrices. -/
theorem PosDef.inv_antitone_real {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hb : B.PosDef)
    (hab : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr hb.det_pos.ne'
  have hr := fractional_sub_affine_eq A 1 B⁻¹ ha.isHermitian
    (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  have hrpos := ha.inv.posSemidef.conjTranspose_mul_mul_same (1 - A * B⁻¹)
  rw [← hr] at hrpos
  have hd := (le_iff.mp hab).conjTranspose_mul_mul_same B⁻¹
  rw [hb.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, B.nonsing_inv_mul hu, one_mul] at hd
  simp only [conjTranspose_one, one_mul, Matrix.mul_one, hb.inv.isHermitian.eq] at hrpos
  apply le_iff.mpr
  convert! hrpos.add hd using 1
  abel

/-- Simultaneously lowering the two positive coefficients in a quadratic trace
decreases it for every Hermitian perturbation. -/
theorem trace_mul_sq_mono_of_posSemidef {V W H : Matrix ι ι ℝ}
    (hW : W.PosSemidef) (hd : (V - W).PosSemidef) (hH : H.IsHermitian) :
    (W * H * W * H).trace ≤ (V * H * V * H).trace := by
  have hV : V.PosSemidef := by simpa using hd.add hW
  have pos (X : Matrix ι ι ℝ) (hX : X.PosSemidef) :
      0 ≤ ((V - W) * H * X * H).trace := by
    have hs : (CFC.sqrt (V - W)).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hh : (H * X * H).PosSemidef := by
      simpa only [hH.eq] using hX.conjTranspose_mul_mul_same H
    have p := (hh.conjTranspose_mul_mul_same (CFC.sqrt (V-W))).trace_nonneg
    rw [hs.eq, hd.trace_sqrt_mul_mul_sqrt, trace_mul_comm (H * X * H)] at p
    simpa only [Matrix.mul_assoc] using p
  have hv := pos V hV
  have hw := pos W hW
  simp only [Matrix.sub_mul, trace_sub] at hv hw
  have cyc : (V * H * W * H).trace = (W * H * V * H).trace := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm (V * H) (W * H)
  linarith

end Matrix

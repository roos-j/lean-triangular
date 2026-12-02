module

public import Triangular.Auto.OffDiagonal.MixedEnergy
public import Triangular.Auto.OffDiagonal.LogResolvent
public import Triangular.Auto.OffDiagonal.GramTrace
public import Triangular.Auto.OffDiagonal.LogDetCurvature
import Mathlib.Tactic

@[expose] public section

open Matrix MeasureTheory
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

noncomputable def fractionalProfile (P : Matrix κ κ ℝ) (N : Matrix κ ν ℝ) (t : ℝ) : ℝ :=
  (Nᵀ * (1 - t • P)⁻¹ * N).trace

omit [DecidableEq ν] in
/-- The fractional part of the mixed energy in domain coordinates. -/
theorem integral_fractionalProfile {P : Matrix κ κ ℝ} (N : Matrix κ ν ℝ)
    (hp : P.PosSemidef) (hc : (1-P).PosDef) :
    IntervalIntegrable (fractionalProfile P N) volume 0 1 ∧
    ∫ t in (0:ℝ)..1, fractionalProfile P N t = (N * Nᵀ * cfc logComplementKernel P).trace := by
  have hN : (N * Nᵀ).IsHermitian := by simpa using isHermitian_mul_conjTranspose_self N
  have eq : fractionalProfile P N = fun t => (N * Nᵀ * (1-t • P)⁻¹).trace := by
    funext t
    exact trace_mul_cycle _ _ _
  rw [eq]
  exact trace_logComplementKernel hp hc hN

/-- The domain formula in the relative entropy gap separates the entropy,
log-determinant and matrix fractional parts. -/
theorem mixedEnergy_domain (δ : ℝ) (J : Matrix ι κ ℝ) (L : Matrix ι ν ℝ)
    (hc : (1 - J * Jᵀ).PosDef) :
    mixedEnergy δ (J * Jᵀ) (L * Lᵀ) =
      (cfc (entropyEnergy δ) (Lᵀ * L)).trace - δ * Real.log (1 - Jᵀ * J).det +
        ∫ t in (0 : ℝ)..1, fractionalProfile (Jᵀ * J) (Jᵀ * L) t := by
  let X := J * Jᵀ
  let Y := L * Lᵀ
  let P := Jᵀ * J
  let N := Jᵀ * L
  let G := cfc logComplementKernel P
  let H := cfc Real.log (1 - X)
  have hp : P.PosSemidef := by simpa [P] using posSemidef_conjTranspose_mul_self J
  have htr : (Y * (-H)).trace = (N * Nᵀ * G).trace := by
    rw [show -H = J * G * Jᵀ from neg_log_one_sub_mul_transpose J hc]
    rw [← Matrix.mul_assoc Y _ Jᵀ, trace_mul_comm _ Jᵀ]
    simp [N,Y,Matrix.transpose_mul,Matrix.mul_assoc]
  have hlog : H.trace = Real.log (1 - P).det := by
    rw [show H.trace = _ from hc.trace_cfc_log_eq_log_det, det_one_sub_mul_comm]
  have hG := trace_cfc_conjTranspose_mul_eq L (entropyEnergy δ) (entropyEnergy_zero δ)
  simp only [conjTranspose_eq_transpose_of_trivial] at hG
  rw [(integral_fractionalProfile N hp (posDef_one_sub_transpose_mul J hc)).2]
  unfold mixedEnergy
  change (cfc (entropyEnergy δ) Y).trace - ((Y + δ • 1) * H).trace =
    (cfc (entropyEnergy δ) (Lᵀ * L)).trace - δ * Real.log (1-P).det + (N*Nᵀ*G).trace
  rw [hG, ← htr, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add,
    trace_smul, Matrix.mul_neg, trace_neg, hlog]
  change (cfc (entropyEnergy δ) Y).trace - ((Y * H).trace + δ * Real.log (1-P).det) = _
  ring

/-- Both terms of the mixed energy are nonnegative on its Gram domain. -/
theorem mixedEnergy_nonneg {δ : ℝ} (hδ : 0 < δ) {X Y : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hc : (1-X).PosDef) (hY : Y.PosSemidef) : 0 ≤ mixedEnergy δ X Y := by
  have hs := hY.add (PosSemidef.one.smul hδ.le)
  have hg : 0 ≤ (cfc (entropyEnergy δ) Y).trace := by
    rw [hY.1.trace_cfc]
    exact Finset.sum_nonneg fun i _ => (entropyEnergy_bounds hδ (hY.eigenvalues_nonneg i)).1
  have affine : cfc (fun x : ℝ => 1-x) X = 1-X := by simpa using hX.1.cfc_one_sub_mul 1
  have hlog : (-cfc Real.log (1-X)).PosSemidef := by
    rw [← affine, ← cfc_comp' Real.log _ X ((X.finite_real_spectrum.image _).continuousOn _)
      (X.finite_real_spectrum.continuousOn _) hX.1.isSelfAdjoint, ← cfc_neg]
    apply nonneg_iff_posSemidef.mp
    apply cfc_nonneg
    intro x hx
    have hx' : 0 ≤ x := (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hX).2 hx
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith [spectrum_lt_one_of_posDef_one_sub hX.1 hc hx])
      (by linarith))
  let S := Y + δ • 1
  have sqrtH := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hp := (hlog.conjTranspose_mul_mul_same (CFC.sqrt S)).trace_nonneg
  rw [sqrtH.eq, hs.trace_sqrt_mul_mul_sqrt, trace_mul_comm, Matrix.mul_neg, trace_neg] at hp
  exact sub_nonneg.mpr ((neg_nonneg.mp hp).trans hg)

/-- Padding both range Grams with zeros of any common dimension preserves the energy. -/
theorem mixedEnergy_zero_extension {κ : Type*} [Fintype κ] [DecidableEq κ]
    (δ : ℝ) {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    mixedEnergy δ (fromBlocks X 0 0 (0 : Matrix κ κ ℝ)) (fromBlocks Y 0 0 (0 : Matrix κ κ ℝ)) =
      mixedEnergy δ X Y := by
  let Z : Matrix κ κ ℝ := 0
  have h₁ : (1 : Matrix (ι ⊕ κ) _ ℝ) - fromBlocks X 0 0 Z =
      fromBlocks (1-X) 0 0 (1 : Matrix κ κ ℝ) := by
    ext (i|i) (j|j) <;> simp [Z, Matrix.one_apply]
  have h₂ : fromBlocks Y 0 0 Z + δ • (1 : Matrix (ι ⊕ κ) _ ℝ) =
      fromBlocks (Y + δ • 1) 0 0 (δ • (1 : Matrix κ κ ℝ)) := by
    rw [← fromBlocks_one (l := ι) (m := κ), fromBlocks_smul, fromBlocks_add]
    simp [Z]
  have tr (A : Matrix ι ι ℝ) : (fromBlocks A 0 0 Z).trace = A.trace := by
    simp [trace, diag_apply, Fintype.sum_sum_type, Z]
  unfold mixedEnergy
  rw [cfc_fromBlocks_zero_zero hY (show Z.IsHermitian from isHermitian_zero),
    h₂, h₁, cfc_fromBlocks_zero_zero ((isHermitian_one.sub hX)) isHermitian_one]
  simp only [Z, cfc_apply_zero, entropyEnergy_zero, map_zero, cfc_apply_one, Real.log_one,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, tr]

end TimeFrequency.DyadicTriangularHilbert

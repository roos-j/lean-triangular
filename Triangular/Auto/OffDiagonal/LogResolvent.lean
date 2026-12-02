module

public import Triangular.Auto.OffDiagonal.TraceMixture
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory
open scoped MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral multiplier whose product with the argument is minus the log of the complement. -/
noncomputable def logComplementKernel (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t*x)⁻¹

private theorem resolvent_denom_pos {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : 0 ≤ x) (hx' : x < 1) :
    0 < 1 - t*x := by linarith [mul_le_mul_of_nonneg_right ht.2 hx]

theorem intervalIntegrable_logComplementKernel {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    IntervalIntegrable (fun t => (1 - t*x)⁻¹) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀ (by fun_prop)
  intro t ht
  exact (resolvent_denom_pos (uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ ht) hx hx').ne'

theorem mul_logComplementKernel {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    x * logComplementKernel x = -Real.log (1 - x) := by
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun t : ℝ => -Real.log (1 - t*x))
      (x * (1 - t*x)⁻¹) t := by
    have hp := resolvent_denom_pos (uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ ht) hx hx'
    convert! (((((hasDerivAt_id t).mul_const x).const_sub 1).log hp.ne').neg) using 1
    simp [div_eq_mul_inv]
  rw [logComplementKernel, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((intervalIntegrable_logComplementKernel hx hx').const_mul x)]
  simp

theorem IsHermitian.cfc_one_sub_mul {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (t : ℝ) :
    cfc (fun x : ℝ => 1 - t*x) P = 1 - t • P := by
  rw [cfc_sub _ _ P (P.finite_real_spectrum.continuousOn _) (P.finite_real_spectrum.continuousOn _),
    cfc_const_one ℝ P hP.isSelfAdjoint, cfc_const_mul_id t P hP.isSelfAdjoint]

theorem spectrum_lt_one_of_posDef_one_sub {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (hc : (1-P).PosDef) {x : ℝ} (hx : x ∈ spectrum ℝ P) : x < 1 := by
  have eq : cfc (fun y : ℝ => 1 - 1*y) P = 1-P := by simpa using hP.cfc_one_sub_mul 1
  have mem : (1 - (1:ℝ)*x) ∈ spectrum ℝ (1-P) := by
    rw [← eq, cfc_map_spectrum _ _ hP.isSelfAdjoint (P.finite_real_spectrum.continuousOn _)]
    exact ⟨x,hx,rfl⟩
  linarith [hc.isStrictlyPositive.spectrum_pos mem]

/-- Integrating the resolvent on a Gram spectrum below one commutes with a fixed
Hermitian trace multiplier. -/
theorem trace_logComplementKernel {P M : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (hc : (1-P).PosDef) (hM : M.IsHermitian) :
    IntervalIntegrable (fun t : ℝ => (M * (1-t • P)⁻¹).trace) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (M * (1-t • P)⁻¹).trace = (M * cfc logComplementKernel P).trace := by
  let K (t x : ℝ) := (1-t*x)⁻¹
  have hx {x : ℝ} (he : x ∈ spectrum ℝ P) : 0 ≤ x ∧ x < 1 :=
    ⟨(posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hP).2 he,
      spectrum_lt_one_of_posDef_one_sub hP.1 hc he⟩
  have mix := hP.1.trace_mul_cfc_mixture (volume.restrict (Ioc 0 1)) hM K logComplementKernel
    (fun x he => ⟨(intervalIntegrable_logComplementKernel (hx he).1 (hx he).2).1,
      (intervalIntegral.integral_of_le zero_le_one).symm⟩)
  have eq : (fun t => (M * cfc (K t) P).trace) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t : ℝ => (M * (1-t • P)⁻¹).trace := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := cfc_inv (fun x => 1-t*x) P (fun x he =>
      (resolvent_denom_pos ⟨ht.1.le,ht.2⟩ (hx he).1 (hx he).2).ne')
      (P.finite_real_spectrum.continuousOn _) hP.1.isSelfAdjoint
    rw [hP.1.cfc_one_sub_mul, ← nonsing_inv_eq_ringInverse] at h
    change (M * cfc (fun x => (1-t*x)⁻¹) P).trace = _
    rw [h]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact ⟨mix.1.congr eq, (integral_congr_ae eq).symm.trans mix.2⟩

/-- Strict positivity of the complement transfers between the range and domain Grams,
including for rectangular matrices. -/
theorem posDef_one_sub_transpose_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (hc : (1 - J * Jᵀ).PosDef) : (1 - Jᵀ * J).PosDef := by
  let : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  let : Invertible (1 : Matrix κ κ ℝ) := invertibleOne
  have block : (fromBlocks (1 : Matrix ι ι ℝ) J Jᴴ (1 : Matrix κ κ ℝ)).PosSemidef := (PosDef.fromBlocks₂₂ (1 : Matrix ι ι ℝ) J (D := 1) PosDef.one).mpr
    (by simpa only [inv_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] using hc.posSemidef)
  have ps := (PosDef.fromBlocks₁₁ J (1 : Matrix κ κ ℝ) PosDef.one).mp block
  simp only [inv_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] at ps
  exact ps.posDef_iff_det_ne_zero.mpr (by rw [det_one_sub_mul_comm]; exact hc.det_pos.ne')

/-- The matrix logarithm of a range Gram complement factors through the domain Gram. -/
theorem neg_log_one_sub_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (hc : (1 - J * Jᵀ).PosDef) :
    -cfc Real.log (1 - J * Jᵀ) = J * cfc logComplementKernel (Jᵀ * J) * Jᵀ := by
  let X := J * Jᵀ
  let P := Jᵀ * J
  have hX : X.PosSemidef := by simpa [X] using posSemidef_self_mul_conjTranspose J
  have hP : P.IsHermitian := by simpa [P] using isHermitian_conjTranspose_mul_self J
  have slide := hX.1.cfc_mul_eq_mul_cfc hP (Matrix.mul_assoc J Jᵀ J) logComplementKernel
  have affine : cfc (fun x : ℝ => 1-x) X = 1-X := by simpa using hX.1.cfc_one_sub_mul 1
  change -cfc Real.log (1-X) = J * cfc logComplementKernel P * Jᵀ
  rw [← slide, Matrix.mul_assoc, show J * Jᵀ = X from rfl, hX.1.cfc_mul]
  rw [← affine, ← cfc_comp' Real.log (fun x : ℝ => 1-x) X
    ((X.finite_real_spectrum.image _).continuousOn _) (X.finite_real_spectrum.continuousOn _)
    hX.1.isSelfAdjoint, ← cfc_neg]
  apply cfc_congr
  intro x hx
  change -Real.log (1 - x) = logComplementKernel x * x
  rw [mul_comm]
  exact (mul_logComplementKernel ((posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hX).2 hx)
    (spectrum_lt_one_of_posDef_one_sub hX.1 hc hx)).symm

end Matrix

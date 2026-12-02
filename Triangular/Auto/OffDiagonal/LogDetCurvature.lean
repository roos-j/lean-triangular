module

public import Triangular.Auto.OffDiagonal.MidpointRemainder
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

open scoped MatrixOrder Matrix.Norms.Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real positive definite matrix the trace of its spectral logarithm
is the logarithm of its determinant. -/
theorem PosDef.trace_cfc_log_eq_log_det {A : Matrix ι ι ℝ} (ha : A.PosDef) :
    (cfc Real.log A).trace = Real.log A.det := by
  rw [ha.isHermitian.trace_cfc, ha.isHermitian.det_eq_prod_eigenvalues]
  exact (Real.log_prod (fun i _ => (ha.eigenvalues_pos i).ne')).symm

/-- First and second variations of the negative log determinant along an affine
line, wherever its determinant is nonzero. -/
theorem negLogDet_line_derivatives (A H : Matrix ι ι ℝ) (t : ℝ)
    (hu : IsUnit (A + t • H).det) :
    let S := fun s : ℝ => A + s • H
    let first := fun s => -((S s)⁻¹ * H).trace
    HasDerivAt (fun s => -Real.log (S s).det) (first t) t ∧
      HasDerivAt first (((S t)⁻¹ * H * (S t)⁻¹ * H).trace) t := by
  intro S first
  have hd : HasDerivAt S H t := by
    simpa only [S, id_eq, one_smul] using! ((hasDerivAt_id t).smul_const H).const_add A
  change IsUnit (S t).det at hu
  constructor
  · have h := (differentiable_det (S t)).hasFDerivAt.comp_hasDerivAt t hd
    have hJacobi := h.congr_deriv (fderiv_det_apply hu H)
    simpa only [first, Function.comp_apply, mul_div_cancel_left₀ _ hu.ne_zero] using!
      (hJacobi.log hu.ne_zero).neg
  · obtain ⟨u, he⟩ := (isUnit_iff_isUnit_det (S t)).mpr hu
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hd he
    have hinv : HasDerivAt (fun s => (S s)⁻¹) (-((S t)⁻¹ * H * (S t)⁻¹)) t := by
      simpa [Matrix.nonsing_inv_eq_ringInverse, he, ContinuousLinearMap.mulLeftRight_apply] using! h
    have ht := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hinv.mul_const H)
    apply ht.neg.congr_deriv
    change -((-((S t)⁻¹ * H * (S t)⁻¹)) * H).trace = _
    simp

/-- Twice the midpoint convexity gap of the negative log determinant is the
integral of a squared Hilbert–Schmidt norm against the triangular weight. -/
theorem negLogDet_midpoint_eq_integral (A H : Matrix ι ι ℝ) (hH : H.IsHermitian)
    (hpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (A + t • H).PosDef) :
    let S := fun t : ℝ => A + t • H
    let B := fun t => CFC.sqrt ((S t)⁻¹) * H * CFC.sqrt ((S t)⁻¹);
    -Real.log (S (-1)).det - Real.log (S 1).det + 2 * Real.log A.det =
      (∫ t in (-1 : ℝ)..0, (1 + t) * ((B t)ᴴ * B t).trace) +
        ∫ t in (0 : ℝ)..1, (1 - t) * ((B t)ᴴ * B t).trace := by
  intro S B
  let h := fun t => ((S t)⁻¹ * H * (S t)⁻¹ * H).trace
  have jets (t) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :=
    negLogDet_line_derivatives A H t (isUnit_iff_ne_zero.mpr (hpos t ht).det_pos.ne')
  have cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) := by
    intro t ht
    have hs : Continuous S := continuous_const.add (continuous_id.smul continuous_const)
    have hi : ContinuousAt (fun u => (S u)⁻¹) t :=
      (continuousAt_matrix_inv (S t) (by
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hpos t ht).det_pos.ne')).comp hs.continuousAt
    exact (continuous_id.matrix_trace.continuousAt.comp
      (((hi.mul continuousAt_const).mul hi).mul continuousAt_const)).continuousWithinAt
  have hh (t) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : h t = ((B t)ᴴ * B t).trace := by
    have hs := (hpos t ht).inv.posSemidef
    have hb : (B t).IsHermitian := isHermitian_sqrt_mul_mul_sqrt _ hH
    rw [hb.eq, show (B t * B t).trace = _ from hs.trace_sqrt_mul_mul_sqrt_mul_self H]
    dsimp only [h, S]
    rw [trace_mul_comm (_ * _ * _) H]
    simp only [Matrix.mul_assoc]
  have eqn := midpoint_gap_eq_integral_second (fun t ht => (jets t ht).1)
    (fun t ht => (jets t ht).2) cont
  have hleft : (∫ t in (-1 : ℝ)..0, (1+t) * h t) = _ :=
    intervalIntegral.integral_congr (fun t ht => congrArg ((1+t) * ·)
      (hh t (by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨ht.1, ht.2.trans (by norm_num)⟩)))
  have hright : (∫ t in (0 : ℝ)..1, (1-t) * h t) = _ :=
    intervalIntegral.integral_congr (fun t ht => congrArg ((1-t) * ·)
      (hh t (by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ⟨le_trans (by norm_num) ht.1, ht.2⟩)))
  rw [← hleft, ← hright, ← eqn]
  simp [S]
  ring

end Matrix

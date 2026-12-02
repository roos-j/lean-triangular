module

public import Triangular.Auto.OffDiagonal.TraceEnergies
public import Triangular.Auto.OffDiagonal.TraceConvex
public import Triangular.Auto.OffDiagonal.TraceLipschitz
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv

public section

open MeasureTheory Set Matrix

namespace TimeFrequency.DyadicTriangularHilbert

theorem hasDerivAt_entropyEnergy {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    HasDerivAt (entropyEnergy d) (Real.log (1 + x/d)) x := by
  have pos : 0 < 1 + x / d := by positivity
  have hlog := (((hasDerivAt_id x).div_const d).const_add 1).log pos.ne'
  apply ((((hasDerivAt_id x).add_const d).mul hlog).sub (hasDerivAt_id x)).congr_deriv
  dsimp
  field_simp
  ring

theorem entropyEnergy_increment {d x y M : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hxy : x ≤ y) (hyM : y ≤ M) :
    0 ≤ entropyEnergy d y - entropyEnergy d x ∧
      entropyEnergy d y - entropyEnergy d x ≤ Real.log (1 + M/d) * (y-x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hc : ContinuousOn (entropyEnergy d) (Icc x y) :=
    fun z hz => (hasDerivAt_entropyEnergy hd (hx.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hlt hc
    (fun z hz => hasDerivAt_entropyEnergy hd (hx.trans hz.1.le))
  have hz₀ := hx.trans hz.1.le
  have hn : 0 ≤ Real.log (1 + z/d) := Real.log_nonneg (by linarith [div_nonneg hz₀ hd.le])
  have hu : Real.log (1 + z/d) ≤ Real.log (1 + M/d) :=
    Real.log_le_log (by positivity) (by gcongr; exact hz.2.le.trans hyM)
  rw [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he |>.symm]
  exact ⟨mul_nonneg hn (sub_nonneg.mpr hlt.le), mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hlt.le)⟩

theorem convexOn_entropyEnergy {d : ℝ} (hd : 0 < d) :
    ConvexOn ℝ (Ici 0) (entropyEnergy d) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
  · exact fun x hx => (hasDerivAt_entropyEnergy hd hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hasDerivAt_entropyEnergy hd (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hasDerivAt_entropyEnergy hd (interior_subset hx)).deriv,
      (hasDerivAt_entropyEnergy hd (interior_subset hy)).deriv]
    have hx₀ : 0 ≤ x := interior_subset hx
    exact Real.log_le_log (by positivity) (by gcongr)

theorem convexOn_logRemainder {h : ℝ} (hh : 0 < h) :
    ConvexOn ℝ (Ici 0) (logRemainder h) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+x/h ∈ Ioi 0 by change 0 < 1+x/h; positivity)
    (show 1+y/h ∈ Ioi 0 by change 0 < 1+y/h; positivity) ha hb hab
  have he : a * (1+x/h) + b * (1+y/h) = 1 + (a*x+b*y)/h := by
    linear_combination hab
  simp only [smul_eq_mul, he, add_div, mul_div_assoc] at hlog
  simp only [smul_eq_mul, logRemainder, add_div, mul_div_assoc]
  linarith

theorem convexOn_smallEnergy : ConvexOn ℝ (Ici 0) smallEnergy := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hAx := (intervalIntegrable_smallEnergy hx).const_mul a
  have hBy := (intervalIntegrable_smallEnergy hy).const_mul b
  simp only [smallEnergy, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hAx hBy]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_smallEnergy (by positivity)) (hAx.add hBy)
  intro t ht
  have h := (convexOn_logRemainder ht.1).2 hx hy ha hb hab
  simpa only [smul_eq_mul, add_mul, mul_assoc] using mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg t)

theorem convexOn_trace_entropyEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℝ} (hd : 0 < d) :
    ConvexOn ℝ {A : Matrix ι ι ℝ | A.PosSemidef} (fun A => (cfc (entropyEnergy d) A).trace) :=
  convexOn_trace_cfc_of_convexOn (convexOn_entropyEnergy hd)

theorem convexOn_trace_smallEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConvexOn ℝ {A : Matrix ι ι ℝ | A.PosSemidef} (fun A => (cfc smallEnergy A).trace) :=
  convexOn_trace_cfc_of_convexOn convexOn_smallEnergy

end TimeFrequency.DyadicTriangularHilbert

module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

public section

open Set Filter MeasureTheory Topology

/-- Integral of the squared scalar resolvent on a half-line disjoint from its pole. -/
theorem integral_Ioi_inv_sq_add {d c : ℝ} (hd : 0 < d + c) :
    ∫ x in Ioi d, ((x + c) ^ 2)⁻¹ = (d + c)⁻¹ := by
  have hdv (x : ℝ) (hx : x ∈ Ici d) :
      HasDerivAt (fun y : ℝ => -(y + c)⁻¹) (((x + c) ^ 2)⁻¹) x := by
    have hx' : x + c ≠ 0 := ne_of_gt (by linarith [hx.out])
    simpa [div_eq_mul_inv] using! (((hasDerivAt_id x).add_const c).inv hx').neg
  have hlim : Tendsto (fun y : ℝ => -(y + c)⁻¹) atTop (𝓝 0) := by
    simpa using! (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).neg
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hdv (fun _ _ => by positivity) hlim

theorem integrableOn_Ioi_mul_resolvent {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (fun x => ((x + a) * (x + b))⁻¹) (Ioi d) := by
  have hi : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi d) := by
    simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : ((-2:ℤ):ℝ) < -1) hd
  apply hi.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := hd.trans hx.out
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply inv_anti₀ (by positivity)
  rw [sq]
  gcongr <;> linarith

/-- A lower bound for the integrated product of two positive scalar resolvents. -/
theorem inv_add_add_le_integral_Ioi_mul_resolvent {d a b : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d + (a + b))⁻¹ ≤ ∫ x in Ioi d, ((x + a) * (x + b))⁻¹ := by
  rw [← integral_Ioi_inv_sq_add (c := a + b) (by positivity : 0 < d + (a+b))]
  refine setIntegral_mono_on (by simpa only [sq] using integrableOn_Ioi_mul_resolvent hd (add_nonneg ha hb) (add_nonneg ha hb))
    (integrableOn_Ioi_mul_resolvent hd ha hb) measurableSet_Ioi ?_
  intro x hx
  have hx' := hd.trans hx.out
  apply inv_anti₀ (by positivity)
  rw [sq]
  gcongr <;> linarith

module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Topology

namespace TimeFrequency.DyadicTriangularHilbert

noncomputable def logRemainder (h x : ℝ) : ℝ := x / h - Real.log (1 + x / h)

noncomputable def entropyEnergy (d x : ℝ) : ℝ := (x + d) * Real.log (1 + x / d) - x

theorem logRemainder_nonneg {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) : 0 ≤ logRemainder h x := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + x/h by positivity)
  simp only [logRemainder]
  linarith

theorem entropyEnergy_bounds {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    0 ≤ entropyEnergy d x ∧ entropyEnergy d x ≤ x * Real.log (1 + x / d) := by
  have pos : 0 < 1 + x / d := by positivity
  have hd' : 0 < x + d := by positivity
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos pos) hd'.le
  have he : (x + d) * (1 - (1 + x/d)⁻¹) = x := by field_simp; ring
  rw [he] at hl
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos pos) hd.le
  have hdx : d * (1 + x / d - 1) = x := by field_simp; ring
  rw [hdx] at hu
  constructor <;> dsimp [entropyEnergy] <;> nlinarith

@[simp] theorem entropyEnergy_zero (d : ℝ) : entropyEnergy d 0 = 0 := by simp [entropyEnergy]

/-- The entropy energy is the positive mixture of logarithmic remainders over
resolvent shifts from `d` to infinity. -/
theorem integral_logRemainder (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) :
    IntegrableOn (fun h => logRemainder h x) (Ioi d) ∧
      ∫ h in Ioi d, logRemainder h x = entropyEnergy d x := by
  let G (h : ℝ) := -((x+h) * Real.log (1+x/h))
  have deriv (h) (hh : h ∈ Ici d) : HasDerivAt G (logRemainder h x) h := by
    have hp := hd.trans_le hh
    have pos : 0 < 1 + x/h := by positivity
    have hlog := (((hasDerivAt_const h x).div (hasDerivAt_id h) hp.ne').const_add 1).log pos.ne'
    apply ((((hasDerivAt_id h).const_add x).mul hlog).neg).congr_deriv
    dsimp [logRemainder]
    field_simp
    ring
  have ht : Tendsto G atTop (𝓝 (-x)) := by
    have low : ∀ᶠ h : ℝ in atTop, -(x + x^2 / h) ≤ G h := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      have p := (entropyEnergy_bounds hh hx).2
      have b := Real.log_le_sub_one_of_pos (show 0 < 1+x/h by positivity)
      have b' := mul_le_mul_of_nonneg_left b hx
      dsimp [G, entropyEnergy] at *
      have eq : x * (1 + x/h - 1) = x^2/h := by ring
      linarith
    have high : ∀ᶠ h : ℝ in atTop, G h ≤ -x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      have he := (entropyEnergy_bounds hh hx).1
      dsimp [G, entropyEnergy] at *
      linarith
    have hz : Tendsto (fun h : ℝ => x^2 / h) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := x^2)).mul tendsto_inv_atTop_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using!
      ((tendsto_const_nhds (x := x)).add hz).neg) tendsto_const_nhds low high
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' deriv (fun h hh => logRemainder_nonneg (hd.trans hh) hx) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' deriv (fun h hh => logRemainder_nonneg (hd.trans hh) hx) ht]
  simp only [G, entropyEnergy]
  ring

theorem logRemainder_increment {x y h : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 < h) :
    0 ≤ logRemainder h y - logRemainder h x ∧
      logRemainder h y - logRemainder h x ≤ (y - x)/h := by
  have hy := hx.trans hxy
  have px : 0 < 1 + x/h := by positivity
  have py : 0 < 1 + y/h := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos py px)
  rw [Real.log_div py.ne' px.ne'] at hlog
  have he : (1+y/h)/(1+x/h)-1 = (y-x)/(h+x) := by field_simp; ring
  have hdiv : (y-x)/(h+x) ≤ (y-x)/h :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hh (by linarith)
  have hmono := Real.log_le_log px (show 1+x/h ≤ 1+y/h by gcongr)
  rw [he] at hlog
  dsimp [logRemainder]
  have hb := hlog.trans hdiv
  rw [sub_div] at hb ⊢
  constructor <;> linarith

/-- The square-root mixture used to detect small singular values. -/
noncomputable def smallEnergy (x : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..1, logRemainder h x * Real.sqrt h

@[simp] theorem smallEnergy_zero : smallEnergy 0 = 0 := by simp [smallEnergy, logRemainder]

private theorem halfPower_eq {h : ℝ} (hh : 0 ≤ h) :
    h ^ (-(1/2 : ℝ)) = (Real.sqrt h)⁻¹ := by
  rw [Real.rpow_neg hh, Real.sqrt_eq_rpow]

private theorem smallEnergy_integrand_bound {x y h : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hh : 0 < h) :
    0 ≤ (logRemainder h y - logRemainder h x) * Real.sqrt h ∧
    (logRemainder h y - logRemainder h x) * Real.sqrt h ≤ (y-x) * h ^ (-(1/2 : ℝ)) := by
  obtain ⟨hl,hu⟩ := logRemainder_increment hx hxy hh
  refine ⟨mul_nonneg hl (Real.sqrt_nonneg _), (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)).trans_eq ?_⟩
  rw [halfPower_eq hh.le]
  field_simp [Real.sqrt_ne_zero'.mpr hh]
  rw [Real.sq_sqrt hh.le]

theorem intervalIntegrable_smallEnergy {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun h => logRemainder h x * Real.sqrt h) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2 : ℝ))
    (a := 0) (b := 1)).1.const_mul x
  apply hi.mono' (by unfold logRemainder; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  have hb := (smallEnergy_integrand_bound (x := 0) le_rfl hx hh.1)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (logRemainder_nonneg hh.1 hx) (Real.sqrt_nonneg _))]
  simpa [logRemainder] using hb.2

/-- Monotonicity and the sharp upper Lipschitz constant used when discarding
rows and columns in the masked trace. -/
theorem smallEnergy_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ smallEnergy y - smallEnergy x ∧ smallEnergy y - smallEnergy x ≤ 2 * (y-x) := by
  have hy := hx.trans hxy
  have hi := (intervalIntegrable_smallEnergy hy).sub (intervalIntegrable_smallEnergy hx)
  unfold smallEnergy
  rw [← intervalIntegral.integral_sub (intervalIntegrable_smallEnergy hy) (intervalIntegrable_smallEnergy hx)]
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro h hh
    rw [← sub_mul]
    rcases eq_or_lt_of_le hh.1 with rfl | hp
    · simp
    · exact (smallEnergy_integrand_bound hx hxy hp).1
  · have hle := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2 : ℝ))).const_mul (y-x))
      (fun h hh => by simpa only [Pi.sub_apply, ← sub_mul] using (smallEnergy_integrand_bound hx hxy hh.1).2)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring

end TimeFrequency.DyadicTriangularHilbert

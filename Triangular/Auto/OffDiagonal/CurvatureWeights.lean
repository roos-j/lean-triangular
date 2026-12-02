module

public import Triangular.Auto.OffDiagonal.ResolventIntegral
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped Topology

namespace TimeFrequency.DyadicTriangularHilbert

/-- Integrating the two resolvent factors yields the weight in the entropy gap. -/
theorem entropy_curvature_weight {d s t : ℝ} (hd : 0 < d) :
    (4 * (d + s ^ 2 + t ^ 2))⁻¹ ≤
      ∫ h in Ioi d, ((h + 4 * s ^ 2) * (h + 4 * t ^ 2))⁻¹ := by
  refine le_trans ?_ (inv_add_add_le_integral_Ioi_mul_resolvent hd
    (by positivity : 0 ≤ 4 * s ^ 2) (by positivity : 0 ≤ 4 * t ^ 2))
  apply inv_anti₀ (by positivity)
  linarith

/-- For two positive singular values at most one, the square-root mixture
detects their reciprocal sum, with an absolute constant. -/
theorem small_curvature_weight {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ 1) (ht' : t ≤ 1) :
    (100 * (s + t))⁻¹ ≤ ∫ h in (0 : ℝ)..1,
      Real.sqrt h / ((h + 4 * s ^ 2) * (h + 4 * t ^ 2)) := by
  let m := max s t
  have hm : 0 < m := lt_of_lt_of_le hs (le_max_left ..)
  have hsm : s ≤ m := le_max_left .. 
  have htm : t ≤ m := le_max_right ..
  have hm1 : m ≤ 1 := max_le hs' ht'
  have hms : m ≤ s + t := max_le (by linarith) (by linarith)
  let f (h : ℝ) := Real.sqrt h / ((h + 4 * s ^ 2) * (h + 4 * t ^ 2))
  have hI {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply Real.continuous_sqrt.continuousOn.div (by fun_prop)
    intro x hx
    have hx' := ha.trans ((uIcc_of_le hab ▸ hx).1)
    positivity
  have hwin : m ^ 2 / 2 ≤ m ^ 2 := by nlinarith [sq_nonneg m]
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1-m), mul_nonneg hm.le (sub_nonneg.mpr hm1)]
  have hmin (h : ℝ) (hh : h ∈ Icc (m ^ 2 / 2) (m ^ 2)) :
      (m / 2) / ((5 * m ^ 2) ^ 2) ≤ f h := by
    have hpos : 0 ≤ h := (by positivity : 0 ≤ m ^ 2 / 2).trans hh.1
    have hn : m / 2 ≤ Real.sqrt h := by
      apply (Real.le_sqrt (by positivity) hpos).mpr
      nlinarith [hh.1, sq_nonneg m]
    have hden : (h + 4 * s ^ 2) * (h + 4 * t ^ 2) ≤ (5 * m ^ 2) ^ 2 := by
      rw [sq (5 * m ^ 2)]
      gcongr <;> nlinarith [hh.2, sq_le_sq' (by linarith : -m ≤ s) hsm,
        sq_le_sq' (by linarith : -m ≤ t) htm]
    exact div_le_div₀ (by positivity) hn (by positivity) hden
  calc
    _ ≤ (100 * m)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    _ = ∫ _ in m ^ 2 / 2..m ^ 2, (m / 2) / ((5 * m ^ 2) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    _ ≤ ∫ h in m ^ 2 / 2..m ^ 2, f h :=
      intervalIntegral.integral_mono_on hwin intervalIntegrable_const (hI (by positivity) hwin) hmin
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by positivity) hwin hm2 _ (hI le_rfl zero_le_one)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
      dsimp [f]
      have := hh.1
      positivity

end TimeFrequency.DyadicTriangularHilbert

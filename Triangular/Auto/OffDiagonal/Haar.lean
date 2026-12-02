module

public import Triangular.Auto.OffDiagonal.Form
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open Set MeasureTheory
open scoped ENNReal

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem halfLine_interval (k : ℤ) (n : ℕ) :
    μ1 (interval k n) = ENNReal.ofReal (2 ^ k) := by
  have hs : interval k n ⊆ Ici 0 := fun x hx ↦ le_trans (by positivity) hx.1
  rw [μ1, Measure.restrict_apply (show MeasurableSet (interval k n) from measurableSet_Ico), inter_eq_left.mpr hs,
    interval, Real.volume_Ico]
  congr 1
  ring

theorem interval_halves (k : ℤ) (n : ℕ) :
    interval (k - 1) (2 * n) ∪ interval (k - 1) (2 * n + 1) = interval k n := by
  unfold interval
  push_cast
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring_nf
  apply Ico_union_Ico_eq_Ico <;> have := zpow_pos (by norm_num : (0:ℝ) < 2) k <;> linarith

theorem disjoint_interval_halves (k : ℤ) (n : ℕ) :
    Disjoint (interval (k - 1) (2 * n)) (interval (k - 1) (2 * n + 1)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge hy.1) (by simpa [interval] using hx.2)

/-- The absolute value of the unnormalized Haar factor is the interval indicator. -/
theorem abs_haar (k : ℤ) (n : ℕ) (x : ℝ) :
    |haar k n x| = (interval k n).indicator 1 x := by
  rw [← interval_halves]
  have hd := Set.disjoint_left.mp (disjoint_interval_halves k n)
  by_cases hl : x ∈ interval (k - 1) (2 * n)
  · simp [haar, hl, hd hl]
  · by_cases hr : x ∈ interval (k - 1) (2 * n + 1) <;> simp [haar, hl, hr]

end TimeFrequency.DyadicTriangularHilbert

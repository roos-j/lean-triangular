module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

@[expose] public section

open Real Finset
noncomputable section

namespace Real.AmplitudeLevels

variable {ι : Type*} [Fintype ι] (α : ℝ) (f : ι → ℝ)

/-- Level of the local contribution to the `1/α` power of the norm. -/
def level (i : ι) : ℤ := ⌊log |f i| / α⌋

def levels : Finset ℤ := univ.image (level α f)

def band [DecidableEq ι] (n : ℤ) : Finset ι :=
  (univ.filter fun i => f i ≠ 0).filter fun i => level α f i = n

def piece [DecidableEq ι] (n : ℤ) : ι → ℝ := fun i => if i ∈ band α f n then f i else 0

theorem sum_piece [DecidableEq ι] : ∑ n ∈ levels α f, piece α f n = f := by
  classical
  funext i
  simp only [Finset.sum_apply, piece, band, mem_filter, mem_univ, true_and]
  by_cases hi : f i = 0
  · simp [hi]
  · simp [hi, levels]

omit [Fintype ι] in
private theorem log_bounds {α : ℝ} (hα : 0 < α) (i : ι) :
    α * (level α f i : ℝ) ≤ log |f i| ∧ log |f i| < α * ((level α f i : ℝ)+1) := by
  constructor
  · simpa only [level,mul_comm α] using (le_div_iff₀ hα).mp (Int.floor_le (log |f i| / α))
  · simpa only [level,mul_comm α] using (div_lt_iff₀ hα).mp (Int.lt_floor_add_one (log |f i| / α))

theorem abs_piece_le [DecidableEq ι] {α : ℝ} (hα : 0 < α) (n : ℤ) (i : ι) :
    |piece α f n i| ≤ if i ∈ band α f n then exp (α * (n+1)) else 0 := by
  by_cases hi : i ∈ band α f n
  · obtain ⟨hne,heq⟩ : f i ≠ 0 ∧ level α f i = n := by simpa [band] using hi
    have h := (log_bounds f hα i).2
    rw [heq] at h
    rw [piece,ite_eq_left hi,ite_eq_left hi, ← exp_log (abs_pos.mpr hne)]
    exact exp_le_exp.mpr h.le
  · simp [piece,hi]

/-- The total weighted mass of the levels is bounded by the input power integral,
including when the weight has atoms of mass zero. -/
theorem sum_exp_mul_mass_le [DecidableEq ι] {α : ℝ} (hα : 0 < α) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) :
    ∑ n ∈ levels α f, exp (n:ℝ) * ∑ i ∈ band α f n, μ i ≤ ∑ i, μ i * |f i| ^ α⁻¹ := by
  classical
  let s := univ.filter fun i => f i ≠ 0
  have maps (i : ι) (_ : i ∈ s) : level α f i ∈ levels α f := mem_image_of_mem _ (mem_univ _)
  calc
    _ ≤ ∑ n ∈ levels α f, ∑ i ∈ band α f n, μ i * |f i| ^ α⁻¹ := by
      apply sum_le_sum
      intro n _
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hne,heq⟩ : f i ≠ 0 ∧ level α f i = n := by simpa [band] using hi
      rw [mul_comm, rpow_def_of_pos (abs_pos.mpr hne)]
      apply mul_le_mul_of_nonneg_left _ (hμ i)
      apply exp_le_exp.mpr
      have h := (log_bounds f hα i).1
      rwa [← div_eq_mul_inv, le_div_iff₀ hα, mul_comm, ← heq]
    _ = ∑ i ∈ s, μ i * |f i| ^ α⁻¹ := sum_fiberwise_of_maps_to maps _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity [hμ i]

end Real.AmplitudeLevels

module

public import Triangular.Auto.OffDiagonal.FiberExceptional
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

/-- Upper threshold for the layer at distance `j` from density one. -/
def densityThreshold (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹

theorem densityThreshold_pos (j : ℕ) : 0 < densityThreshold j := by unfold densityThreshold; positivity

theorem densityThreshold_le_one (j : ℕ) : densityThreshold j ≤ 1 := by
  rw [densityThreshold, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)

theorem densityThreshold_succ (j : ℕ) : densityThreshold (j+1) = densityThreshold j / 2 := by
  simp [densityThreshold,pow_succ,div_eq_mul_inv, mul_comm]

/-- The final layer contains every remaining point of low density, including density zero. -/
def densityLayer (E G : Finset (ℕ × ℕ)) (D : Finset ℕ) (n j : ℕ) :=
  G.filter fun p => fiberDensity E D p ≤ densityThreshold j ∧
    (j = n ∨ densityThreshold (j+1) < fiberDensity E D p)

theorem densityLayer_card (E G D) (n j : ℕ)
    (h : densityThreshold n * G.card ≤ E.card) :
    densityThreshold j * (densityLayer E G D n j).card ≤ 2 * E.card := by
  by_cases hj : j = n
  · subst j
    have hc := card_le_card (filter_subset _ G : densityLayer E G D n n ⊆ G)
    have h' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc : (_:ℝ) ≤ _)
      (densityThreshold_pos n).le).trans h
    exact h'.trans (by linarith [show (0:ℝ) ≤ E.card by positivity])
  have sub : densityLayer E G D n j ⊆ exceptionalSquares E D (densityThreshold (j+1)) := by
    intro p hp
    exact (mem_exceptionalSquares (densityThreshold_pos _).le).mpr
      (((mem_filter.mp hp).2.2).resolve_left hj)
  have hc := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub) : (_:ℝ) ≤ _)
    (densityThreshold_pos (j+1)).le
  have cap := hc.trans (exceptionalSquares_card E D (densityThreshold_pos _).le)
  rw [densityThreshold_succ] at cap
  linarith

def densityPiece (E G : Finset (ℕ × ℕ)) (D : Finset ℕ) (n j : ℕ) (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p ∈ densityLayer E G D n j then f p else 0

theorem densityPiece_bound (E G D n j) {f : ℕ × ℕ → ℝ}
    (hf : ∀ p, |f p| ≤ if p ∈ G then 1 else 0) (p) :
    |densityPiece E G D n j f p| ≤ if p ∈ densityLayer E G D n j then 1 else 0 := by
  by_cases hp : p ∈ densityLayer E G D n j
  · simpa [densityPiece,hp,(mem_filter.mp hp).1] using hf p
  · simp [densityPiece,hp]

theorem densityPiece_density (E G D n j f p) (hp : densityPiece E G D n j f p ≠ 0) :
    fiberDensity E D p ≤ densityThreshold j := by
  by_contra! hi
  apply hp
  have hn : p ∉ densityLayer E G D n j := fun h => hi.not_ge (mem_filter.mp h).2.1
  simp [densityPiece,hn]

theorem sum_densityPiece (E G D n) {f : ℕ × ℕ → ℝ}
    (hf : ∀ p, |f p| ≤ if p ∈ G then 1 else 0) (p) :
    ∑ j ∈ range (n+1), densityPiece E G D n j f p = f p := by
  by_cases hG : p ∈ G
  · let low (j : ℕ) := if fiberDensity E D p ≤ densityThreshold j then f p else 0
    have diff (j : ℕ) (hj : j ∈ range n) : densityPiece E G D n j f p = low j - low (j+1) := by
      have hn := (mem_range.mp hj).ne
      have dec : densityThreshold (j+1) ≤ densityThreshold j := by
        rw [densityThreshold_succ]; linarith [densityThreshold_pos j]
      by_cases h' : fiberDensity E D p ≤ densityThreshold (j+1)
      · simp [densityPiece,densityLayer,hG,hn,h'.trans dec,h'.not_gt,low,h']
      · simp [densityPiece,densityLayer,hG,hn,lt_of_not_ge h',low,h']
    rw [sum_range_succ, sum_congr rfl diff, sum_range_sub']
    have endval : densityPiece E G D n n f p = low n := by simp [densityPiece,densityLayer,hG,low]
    rw [endval,sub_add_cancel]
    have upper : fiberDensity E D p ≤ densityThreshold 0 := by simpa [densityThreshold] using fiberDensity_le_one E D p
    simp [low,upper]
  · have z := hf p
    simp [hG] at z
    simp [densityPiece,z]

/-- A logarithmic number of layers suffices to attain the terminal support bound. -/
theorem exists_density_depth {M A : ℝ} (hM : 0 < M) (hA : M ≤ A) :
    ∃ n : ℕ, densityThreshold n * A ≤ M ∧
      (n:ℝ) ≤ 2*Real.log (A/M)+1 := by
  let R := A/M
  have hr : 1 ≤ R := (one_le_div hM).mpr hA
  have hlog := Real.log_nonneg hr
  let n := ⌈2*Real.log R⌉₊
  have hn : 2*Real.log R ≤ (n:ℝ) := Nat.le_ceil _
  refine ⟨n, ?_, (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Real.log R)).le⟩
  have hex : Real.log R ≤ Real.log ((2:ℝ)^n) := by
    rw [Real.log_pow]
    nlinarith only [hn,mul_nonneg (show 0 ≤ (n:ℝ) by positivity)
      (show 0 ≤ Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have power : R ≤ (2:ℝ)^n := (Real.log_le_log_iff (zero_lt_one.trans_le hr) (by positivity)).mp hex
  have size := (div_le_iff₀ hM).mp power
  rw [densityThreshold, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith only [size]

theorem log_two_div_thresholds (i j : ℕ) :
    Real.log (2/(densityThreshold i * densityThreshold j)) = ((i:ℝ)+j+1)*Real.log 2 := by
  rw [Real.log_div (by norm_num) (mul_ne_zero (densityThreshold_pos i).ne' (densityThreshold_pos j).ne'),
    Real.log_mul (densityThreshold_pos i).ne' (densityThreshold_pos j).ne']
  simp only [densityThreshold, Real.log_inv, Real.log_pow]
  ring

end TimeFrequency.DyadicTriangularHilbert

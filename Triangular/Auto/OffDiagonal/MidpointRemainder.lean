module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

public section

open MeasureTheory Set

/-- The integral remainder on a real segment, with explicit first and second
derivatives. The endpoints may be in either order. -/
theorem sub_affine_eq_integral_second {f g h : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (h t) t)
    (hh : ContinuousOn h (uIcc a b)) :
    f b - f a - (b - a) * g a = ∫ t in a..b, (b - t) * h t := by
  have hd (t) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => (b - s) * g s + f s) ((b - t) * h t) t := by
    convert! (((hasDerivAt_id t).const_sub b).mul (hg t ht)).add (hf t ht) using 1; simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).continuousOn.mul hh).intervalIntegrable)]
  simp
  ring

/-- The centered second difference is the second derivative integrated against
the triangular kernel on the two halves of the interval. -/
theorem midpoint_gap_eq_integral_second {f g h : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (-1) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (-1) 1, HasDerivAt g (h t) t)
    (hh : ContinuousOn h (Icc (-1) 1)) :
    f (-1) + f 1 - 2 * f 0 =
      (∫ t in (-1 : ℝ)..0, (1 + t) * h t) + ∫ t in (0 : ℝ)..1, (1 - t) * h t := by
  have left : uIcc (0 : ℝ) (-1) ⊆ Icc (-1) 1 := by
    rw [uIcc_of_ge (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num)
  have right : uIcc (0 : ℝ) 1 ⊆ Icc (-1) 1 := by
    rw [uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num)
  have hm := sub_affine_eq_integral_second (fun t ht => hf t (left ht))
    (fun t ht => hg t (left ht)) (hh.mono left)
  have hp := sub_affine_eq_integral_second (fun t ht => hf t (right ht))
    (fun t ht => hg t (right ht)) (hh.mono right)
  have neg (t : ℝ) : (-1 - t) * h t = -((1 + t) * h t) := by ring
  simp only [neg, intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1 : ℝ) 0,
    neg_neg] at hm
  linarith


/-- A uniform lower bound on the second derivative gives a quantitative
midpoint gap, including at endpoints where only local derivative data is used. -/
theorem midpoint_sub_ge_of_second_deriv_ge {f g h : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g (h t) t)
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ h t) :
    c ≤ f (-1) + f 1 - 2 * f 0 := by
  let F (t : ℝ) := f t - c / 2 * (t*t)
  have hF (t) (ht : t ∈ Icc (-1 : ℝ) 1) : HasDerivAt F (g t - c * t) t := by
    apply ((hf t ht).sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (c/2))).congr_deriv
    dsimp
    ring
  have hconv : ConvexOn ℝ (Icc (-1) 1) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => g t - c * t)
      (f'' := fun t => h t - c) (convex_Icc ..)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      simpa using! ((hg t (interior_subset ht)).sub ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt
    · exact fun t ht => sub_nonneg.mpr (hc t (interior_subset ht))
  have j := hconv.2 (show (-1:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  norm_num [F, smul_eq_mul] at j
  linarith

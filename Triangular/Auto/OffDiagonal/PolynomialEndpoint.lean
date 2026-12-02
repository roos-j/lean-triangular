module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

public section

open MeasureTheory
open scoped Polynomial

namespace Polynomial

private theorem coeff_X_mul_deriv (r : ℝ[X]) (k : ℕ) :
    (X * derivative r).coeff k = (k : ℝ) * r.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, mul_comm]; norm_cast

/-- Sharp endpoint evaluation in the unweighted polynomial space on the unit interval. -/
theorem eval_zero_sq_le_integral_sq (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    p.eval 0 ^ 2 ≤ ((n : ℝ) + 1)^2 * ∫ t in (0:ℝ)..1, p.eval t ^ 2 := by
  induction n generalizing p with
  | zero =>
    have eq := eq_C_of_natDegree_le_zero hp
    rw [eq]
    simp
  | succ n ih =>
    set m := n+1 with hm
    -- Solve (m+1)r + X r' = p coefficientwise, then cancel the leading
    -- coefficient in q = m r - X r'.
    let r : ℝ[X] := ∑ i ∈ p.support, monomial i (p.coeff i / ((m:ℝ)+1+i))
    have coeff (i) : r.coeff i = p.coeff i / ((m:ℝ)+1+i) := by
      by_cases h : i ∈ p.support
      · simp [r, coeff_monomial, Finsupp.single_apply, h]
      · simp [r, coeff_monomial, Finsupp.single_apply, h, notMem_support_iff.mp h]
    let q := C (m:ℝ) * r - X * derivative r
    have deg : q.natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      simp only [q, coeff_sub, coeff_C_mul, coeff_X_mul_deriv, coeff]
      rcases eq_or_lt_of_le (show m ≤ i by omega) with h | h
      · rw [h, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h)]
        simp
    have eq : C ((m:ℝ)+1) * r + X * derivative r = p := by
      ext i
      rw [coeff_add, coeff_C_mul, coeff_X_mul_deriv, coeff, ← add_mul]
      exact mul_div_cancel₀ _ (by positivity)
    have ev t : p.eval t = ((m:ℝ)+1) * r.eval t + t * (derivative r).eval t := by
      conv_lhs => rw [← eq]
      simp
    have qev t : q.eval t = (m:ℝ) * r.eval t - t * (derivative r).eval t := by simp [q]
    have hd (t : ℝ) : HasDerivAt (fun x : ℝ => (2*(m:ℝ)+1)*x*(r.eval x)^2)
        ((p.eval t)^2 - (q.eval t)^2) t := by
      apply ((HasDerivAt.const_mul (2*(m:ℝ)+1) (hasDerivAt_id t)).mul ((r.hasDerivAt t).pow 2)).congr_deriv
      rw [ev, qev]
      simp only [Pi.pow_apply, id_eq]
      ring
    have hi (f : ℝ[X]) : IntervalIntegrable (fun t : ℝ => (f.eval t)^2) volume 0 1 :=
      (f.continuous.pow 2).intervalIntegrable ..
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((hi p).sub (hi q))
    rw [intervalIntegral.integral_sub (hi p) (hi q)] at hFTC
    have hle : (∫ t in (0:ℝ)..1, q.eval t ^ 2) ≤ ∫ t in (0:ℝ)..1, p.eval t ^ 2 := by
      simp only [mul_one, mul_zero, zero_mul, sub_zero] at hFTC
      linarith [mul_nonneg (by positivity : 0 ≤ 2*(m:ℝ)+1) (sq_nonneg (r.eval 1))]
    have hbound := (ih q deg).trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    have hq := qev 0
    have hp₀ := ev 0
    simp only [zero_mul, sub_zero, add_zero] at hq hp₀
    have hmR : (m : ℝ) = (n:ℝ)+1 := by exact_mod_cast hm
    rw [← hmR, hq, mul_pow] at hbound
    have hr := (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ)^2)).mp hbound
    rw [hp₀, mul_pow]
    exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

end Polynomial

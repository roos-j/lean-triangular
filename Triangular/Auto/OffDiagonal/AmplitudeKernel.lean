module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

public section

open Finset Real

namespace Real

/-- The exponential weights used to sum the differences of two amplitude levels. -/
private noncomputable def levelWeight (θ : ℝ) (i j : ℤ) := exp (-θ * |(i:ℝ) - j|)

private theorem levelWeight_symm (θ : ℝ) (i j : ℤ) : levelWeight θ i j = levelWeight θ j i := by
  simp [levelWeight, abs_sub_comm]

private theorem levelWeight_nonneg (θ : ℝ) (i j : ℤ) : 0 ≤ levelWeight θ i j := (exp_pos _).le

private theorem levelWeight_bound {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℤ) (i : ℤ), ∑ j ∈ s, levelWeight θ i j ≤ K := by
  let f (k : ℤ) := exp (-θ * |(k:ℝ)|)
  have hn : Summable fun k : ℕ => exp (-θ * k) := by
    simpa only [← exp_natCast_mul, mul_comm (-θ)] using
      summable_geometric_of_lt_one (exp_pos (-θ)).le (exp_lt_one_iff.mpr (by linarith : -θ < 0))
  have hf : Summable f := by
    apply Summable.of_nat_of_neg_add_one
    · simpa [f] using hn
    · convert (summable_nat_add_iff 1).mpr hn using 1
      funext n
      simp only [f, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
        abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity), Nat.cast_add, Nat.cast_one]
  refine ⟨∑' k, f k, tsum_nonneg (fun _ => (exp_pos _).le), fun s i => ?_⟩
  let e := Equiv.subLeft i
  have h (j : ℤ) : levelWeight θ i j = f (e j) := by simp [levelWeight,f,e]
  simp_rw [h]
  exact ((e.summable_iff.mpr hf).sum_le_tsum s (fun _ _ => (exp_pos _).le)).trans_eq
    (e.tsum_eq f)

private theorem kernel_sum_left (s t u : Finset ℤ) (w : ℤ → ℤ → ℝ) {K : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hK : 0 ≤ K) (hb : ∀ (s : Finset ℤ) i, ∑ j ∈ s, w i j ≤ K)
    (a : ℤ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, w i j * w i k * a i ≤ K^2 * ∑ i ∈ s, a i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [← sum_mul, ← mul_sum]
  nlinarith [mul_le_mul (hb t i) (hb u i) (sum_nonneg fun k _ => hw i k) hK,
    mul_le_mul_of_nonneg_right (mul_le_mul (hb t i) (hb u i) (sum_nonneg fun k _ => hw i k) hK) (ha i)]

private theorem kernel_sum_middle (s t u : Finset ℤ) (w : ℤ → ℤ → ℝ) {K : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hK : 0 ≤ K) (hb : ∀ (s : Finset ℤ) i, ∑ j ∈ s, w i j ≤ K)
    (a : ℤ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, w i j * w i k * a j ≤ K^2 * ∑ j ∈ t, a j := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  calc
    _ ≤ ∑ i ∈ s, (w j i * K) * a j := by
      apply sum_le_sum
      intro i _
      rw [← sum_mul, ← mul_sum, hsym i j]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb u i) (hw j i)) (ha j)
    _ = ((∑ i ∈ s, w j i) * K) * a j := by simp only [sum_mul]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb s j) hK) (ha j)

/-- A dimension-free summation estimate for three amplitude distributions. The
two exponential factors measure distances from the first level. -/
theorem exists_amplitude_kernel_bound {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s t u : Finset ℤ) (a b c : ℤ → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → (∀ k, 0 ≤ c k) →
      (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, exp (-θ * |(i:ℝ)-j| - θ * |(i:ℝ)-k|) *
        (a i + b j + c k)) ≤ K * ((∑ i ∈ s, a i) + (∑ j ∈ t, b j) + (∑ k ∈ u, c k)) := by
  obtain ⟨K,hK,hb⟩ := levelWeight_bound hθ
  let w := levelWeight θ
  have hw := levelWeight_nonneg θ
  have hs := levelWeight_symm θ
  refine ⟨K^2, sq_nonneg _, fun s t u a b c ha hb' hc => ?_⟩
  have hk (i j k : ℤ) : exp (-θ * |(i:ℝ)-j| - θ * |(i:ℝ)-k|) = w i j * w i k := by
    rw [sub_eq_add_neg, exp_add]; simp [w,levelWeight]
  simp only [hk, mul_add, sum_add_distrib]
  refine add_le_add (add_le_add (kernel_sum_left s t u w hw hK hb a ha)
    (kernel_sum_middle s t u w hw hs hK hb b hb')) ?_
  conv_lhs => enter [2,i]; rw [sum_comm]
  convert kernel_sum_middle s u t w hw hs hK hb c hc using 1
  congr! 3 with i _ k _ j
  ac_rfl

end Real

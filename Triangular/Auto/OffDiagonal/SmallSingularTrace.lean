module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

private theorem contractive_bilinear [DecidableEq ν] (H : Matrix κ ν ℝ)
    (hc : Hᵀ*H ≤ 1) (x : κ → ℝ) (y : ν → ℝ) :
    |∑ i, ∑ j, x i * H i j * y j| ≤ ((∑ i, x i^2) + ∑ j, y j^2)/2 := by
  let z := H *ᵥ y
  have hz : ∑ i, z i ^ 2 ≤ ∑ j, y j ^ 2 := by
    have h := (Matrix.le_iff.mp hc).dotProduct_mulVec_nonneg y
    simp only [star_trivial,sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,
      dotProduct_mulVec y Hᵀ,vecMul_transpose] at h
    simpa only [z,sq,dotProduct] using sub_nonneg.mp h
  have eq : ∑ i, ∑ j, x i * H i j * y j = ∑ i, x i * z i := by
    simp only [z,mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (x i^2+z i^2)/2 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i|-|z i|),sq_abs (x i),sq_abs (z i)]
    _ ≤ _ := by rw [← sum_div,sum_add_distrib]; linarith

/-- Quadratic coefficient supplied by the square-root trace energy. -/
noncomputable def smallPairWeight (a b : ℝ) := a^2*b^2/(a+b)

private theorem largest_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
    a/2 * b^2 ≤ smallPairWeight a b := by
  rcases ha.eq_or_lt with rfl|ha
  · have := le_antisymm hle hb
    simp [this,smallPairWeight]
  rw [smallPairWeight, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha.le (sq_nonneg b)) (sub_nonneg.mpr hle)]

/-- Sum the terms for which the first singular index has the largest value.
The permitted sets of the other two indices may use different rules for ties. -/
private theorem largest_group [DecidableEq ν]
    (a : ι → ℝ) (b : κ → ℝ) (c : ν → ℝ)
    (X : Matrix ι κ ℝ) (Y : Matrix κ ν ℝ) (Z : Matrix ν ι ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j)
    (hY : Yᵀ*Y ≤ 1)
    (P : ι → κ → Prop) (Q : ι → ν → Prop) [DecidableRel P] [DecidableRel Q]
    (hP : ∀ k i, P k i → b i ≤ a k) (hQ : ∀ k j, Q k j → c j ≤ a k) :
    |∑ k, ∑ i, ∑ j, if P k i ∧ Q k j then
        a k*b i*c j*X k i*Y i j*Z j k else 0| ≤
      (∑ k, ∑ i, smallPairWeight (a k) (b i) * (X k i)^2) +
      ∑ j, ∑ k, smallPairWeight (c j) (a k) * (Z j k)^2 := by
  classical
  rw [sum_comm (f := fun j k => smallPairWeight (c j) (a k) * (Z j k)^2), ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  let x i := if P k i then b i*X k i else 0
  let y j := if Q k j then c j*Z j k else 0
  have eq : (∑ i, ∑ j, if P k i ∧ Q k j then a k*b i*c j*X k i*Y i j*Z j k else 0) =
      a k * ∑ i, ∑ j, x i * Y i j * y j := by
    simp only [Finset.mul_sum]
    apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : P k i <;> by_cases hj : Q k j <;> simp [hi,hj,x,y]
    ring
  rw [eq,abs_mul,abs_of_nonneg (ha k)]
  apply (mul_le_mul_of_nonneg_left (contractive_bilinear Y hY x y) (ha k)).trans
  rw [show a k * (((∑ i, x i^2) + ∑ j, y j^2)/2) =
      a k/2 * (∑ i, x i^2) + a k/2 * ∑ j, y j^2 by ring]
  apply add_le_add
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : P k i
    · simpa only [x,ite_eq_left hi,mul_pow,← mul_assoc] using
        mul_le_mul_of_nonneg_right (largest_pair (ha k) (hb i) (hP k i hi)) (sq_nonneg (X k i))
    · simp only [x,ite_eq_right hi,zero_pow (by decide : 2 ≠ 0),mul_zero]
      dsimp only [smallPairWeight]; positivity [ha k,hb i]
  · rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : Q k j
    · have he : smallPairWeight (c j) (a k) = smallPairWeight (a k) (c j) := by
        unfold smallPairWeight; rw [mul_comm,add_comm]
      rw [he]
      simpa only [y,ite_eq_left hj,mul_pow,← mul_assoc] using
        mul_le_mul_of_nonneg_right (largest_pair (ha k) (hc j) (hQ k j hj)) (sq_nonneg (Z j k))
    · simp only [y,ite_eq_right hj,zero_pow (by decide : 2 ≠ 0),mul_zero]
      dsimp only [smallPairWeight]; positivity [ha k,hc j]

private theorem rotate_sum (f : ι → κ → ν → ℝ) :
    ∑ k, ∑ i, ∑ j, f k i j = ∑ i, ∑ j, ∑ k, f k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- The cubic sum in the small-singular-value argument is controlled by the
three quadratic curvature sums. All index sets, including spectral cutoffs,
may be chosen independently. -/
theorem small_singular_cyclic_bound [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (a : ι → ℝ) (b : κ → ℝ) (c : ν → ℝ)
    (X : Matrix ι κ ℝ) (Y : Matrix κ ν ℝ) (Z : Matrix ν ι ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j)
    (hX : Xᵀ*X ≤ 1) (hY : Yᵀ*Y ≤ 1) (hZ : Zᵀ*Z ≤ 1) :
    |∑ k, ∑ i, ∑ j, a k*b i*c j*X k i*Y i j*Z j k| ≤
      2 * ((∑ k, ∑ i, smallPairWeight (a k) (b i) * (X k i)^2) +
        (∑ i, ∑ j, smallPairWeight (b i) (c j) * (Y i j)^2) +
         ∑ j, ∑ k, smallPairWeight (c j) (a k) * (Z j k)^2) := by
  let U k i j := if b i ≤ a k ∧ c j ≤ a k then a k*b i*c j*X k i*Y i j*Z j k else 0
  let V i j k := if c j ≤ b i ∧ a k < b i then b i*c j*a k*Y i j*Z j k*X k i else 0
  let W j k i := if a k < c j ∧ b i < c j then c j*a k*b i*Z j k*X k i*Y i j else 0
  have part (k i j) : a k*b i*c j*X k i*Y i j*Z j k = U k i j + V i j k + W j k i := by
    rcases le_or_gt (b i) (a k) with h|h
    · rcases le_or_gt (c j) (a k) with h'|h'
      · simp [U,V,W,h,h',not_lt_of_ge h,not_lt_of_ge h']
      · have hj := h.trans_lt h'
        simp [U,V,W,h,h'.not_ge,h.not_gt,h',hj,hj.not_ge]
        ring
    · rcases le_or_gt (c j) (b i) with h'|h'
      · simp [U,V,W,h.not_ge,h,h',h'.not_gt]
        ring
      · have hj := h.trans h'
        simp [U,V,W,h.not_ge,h,h'.not_ge,h',hj]
        ring
  have eq : (∑ k, ∑ i, ∑ j, a k*b i*c j*X k i*Y i j*Z j k) =
      (∑ k, ∑ i, ∑ j, U k i j) + (∑ i, ∑ j, ∑ k, V i j k) + ∑ j, ∑ k, ∑ i, W j k i := by
    simp only [part,sum_add_distrib]
    rw [rotate_sum (fun k i j => V i j k), ← rotate_sum W]
  rw [eq]
  apply (abs_add_le ..).trans
  have hU := largest_group a b c X Y Z ha hb hc hY
    (fun k i => b i ≤ a k) (fun k j => c j ≤ a k) (fun _ _ h => h) (fun _ _ h => h)
  have hV := largest_group b c a Y Z X hb hc ha hZ
    (fun i j => c j ≤ b i) (fun i k => a k < b i) (fun _ _ h => h) (fun _ _ h => h.le)
  have hW := largest_group c a b Z X Y hc ha hb hX
    (fun j k => a k < c j) (fun j i => b i < c j) (fun _ _ h => h.le) (fun _ _ h => h.le)
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  dsimp only [U,V,W]
  linarith only [hU,hV,hW]

end TimeFrequency.DyadicTriangularHilbert

module

public import Triangular.Auto.OffDiagonal.FiberAverage
public import Triangular.Auto.OffDiagonal.StepFunctional
public import Triangular.Auto.OffDiagonal.MaskLoss
public import Triangular.Auto.OffDiagonal.MatrixSchur
import Mathlib.Tactic

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem stepAtomIndex_div (d n : ℕ) (i : SignedIndex d) :
    stepAtomIndex d n i / 2^(d+1) = n := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, stepAtomIndex, Nat.mul_comm _ (2^d), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt i.2.isLt, Nat.add_zero]
  cases i.1 <;> simp
  omega

private theorem div_pow_eq_at_ancestor {x y d h : ℕ} (hh : d ≤ h)
    (he : x / 2^d = y / 2^d) : x / 2^h = y / 2^h := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]

/-- The retained fibers at one vertex. The square fixes the opposite interval
at every tested ancestor, so the test depends on just one atom index. -/
def retainedFibers (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (d fixedSide oppositeSide : ℕ)
    (t : ℝ) : Finset (SignedIndex d) :=
  univ.filter fun i => ∀ h ∈ D, d+1 ≤ h →
    ((indexBlock h (oppositeSide * 2^(d+1)) ∩ fiberSection E (stepAtomIndex d fixedSide i)).card : ℝ)
      / 2^h ≤ t

/-- On an admissible triple an input supported where the fiber density is at
most the threshold vanishes on every excluded fiber. -/
theorem mem_retainedFibers_of_density_le (E D) (d u v) (i j : SignedIndex d) {t : ℝ}
    (ht : fiberDensity E D (stepAtomIndex d u i, stepAtomIndex d v j) ≤ t) :
    j ∈ retainedFibers E D d v (u ^^^ v) t := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun h hh hd => ?_⟩
  have he : (stepAtomIndex d u i ^^^ stepAtomIndex d v j) / 2^(d+1) =
      ((u ^^^ v) * 2^(d+1)) / 2^(d+1) := by
    rw [Nat.xor_div_two_pow, stepAtomIndex_div, stepAtomIndex_div, Nat.mul_div_cancel _ (by positivity)]
  have hb : indexBlock h (stepAtomIndex d u i ^^^ stepAtomIndex d v j) =
      indexBlock h ((u ^^^ v)*2^(d+1)) := by
    simp only [indexBlock, div_pow_eq_at_ancestor hd he]
  have hle : fiberAverage E h (stepAtomIndex d u i, stepAtomIndex d v j) ≤
      fiberDensity E D (stepAtomIndex d u i, stepAtomIndex d v j) :=
    by
      unfold fiberDensity
      apply le_max'
      exact mem_insert_of_mem (mem_image_of_mem (fun n => fiberAverage E n _) hh)
  simpa only [fiberAverage,hb] using hle.trans ht

/-- Inserting both ancestor masks into the first edge preserves the signed
local integral. The other two inputs may have either sign. -/
theorem localForm_eq_masked_trace (m : ℤ) (d : ℕ) (q : Tile) (E : Finset (ℕ × ℕ))
    (D : Finset ℕ) (t₁ t₂ : ℝ) (F G H : ℝ × ℝ → ℝ)
    (A B C : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (hA : OnAtomPairs m d q.second q.third F A)
    (hB : OnAtomPairs m d q.first q.third G B)
    (hC : OnAtomPairs m d q.first q.second H C)
    (h₁ : ∀ i k, B i k ≠ 0 → fiberDensity E D
      (stepAtomIndex d q.first i,stepAtomIndex d q.third k) ≤ t₁)
    (h₂ : ∀ i j, C i j ≠ 0 → fiberDensity (E.image Prod.swap) D
      (stepAtomIndex d q.first i,stepAtomIndex d q.second j) ≤ t₂) :
    let k := m + d + 1
    let w := (2 : ℝ) ^ (m-k)
    let s := retainedFibers (E.image Prod.swap) D d q.second q.third t₂
    let t := retainedFibers E D d q.third q.second t₁
    let P := Matrix.diagonal (fun i : SignedIndex d => haarSign i.1)
    localForm k q F G H = 2^(2*k) *
      (P * (w • C) * P * (w • (maskProjection s * A * maskProjection t)) * P * (w • B)ᵀ).trace := by
  intro k w s t P
  rw [localForm_eq_weighted_trace m d q F G H A B C hA hB hC]
  congr 1
  change (P * (w • C) * P * (w • A) * P * (w • B)ᵀ).trace = _
  simp only [P,trace_triangle, Matrix.smul_apply, smul_eq_mul, maskProjection_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases hb : B i l = 0
  · simp [hb]
  by_cases hc : C i j = 0
  · simp [hc]
  have hj : j ∈ s := mem_retainedFibers_of_density_le _ _ _ _ _ i j (h₂ i j hc)
  have hl : l ∈ t := by
    simpa only [t,Tile.first_xor_third] using
      mem_retainedFibers_of_density_le _ _ _ _ _ i l (h₁ i l hb)
  simp [hj,hl]

theorem stepAtomIndex_injective (d n : ℕ) : Function.Injective (stepAtomIndex d n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change (2*n+a.toNat)*2^d+i.val = (2*n+b.toNat)*2^d+j.val at h
  have hi : i.val = j.val := by
    calc
      _ = ((2*n+a.toNat)*2^d+i.val) % 2^d := (Nat.mul_add_mod_of_lt i.isLt).symm
      _ = ((2*n+b.toNat)*2^d+j.val) % 2^d := congrArg (· % 2^d) h
      _ = _ := Nat.mul_add_mod_of_lt j.isLt
  have hp : 0 < 2^d := by positivity
  have hab : 2*n+a.toNat = 2*n+b.toNat := by
    apply Nat.eq_of_mul_eq_mul_right hp
    omega
  have : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext this (Fin.ext hi)

/-- A row passing the test at the current depth has at most its threshold
times the number of atoms in absolute mass. Further omissions are allowed. -/
theorem retainedFiber_sum_le (E D) (d u v : ℕ) {t : ℝ} (hd : d+1 ∈ D)
    {i : SignedIndex d} (hi : i ∈ retainedFibers E D d u v t)
    (f : SignedIndex d → ℝ)
    (hf : ∀ j, |f j| ≤ if (stepAtomIndex d v j,stepAtomIndex d u i) ∈ E then 1 else 0) :
    ∑ j, |f j| ≤ t * (2:ℝ)^(d+1) := by
  let S := univ.filter fun j => (stepAtomIndex d v j,stepAtomIndex d u i) ∈ E
  let V := indexBlock (d+1) (v*2^(d+1)) ∩ fiberSection E (stepAtomIndex d u i)
  have hcard : S.card ≤ V.card := by
    apply card_le_card_of_injOn (stepAtomIndex d v) _ (stepAtomIndex_injective d v).injOn
    intro j hj
    apply mem_inter.mpr
    exact ⟨mem_indexBlock.mpr (by rw [stepAtomIndex_div,Nat.mul_div_cancel _ (by positivity)]),
      mem_fiberSection.mpr (mem_filter.mp hj).2⟩
  calc
    _ ≤ ∑ j : SignedIndex d, if (stepAtomIndex d v j,stepAtomIndex d u i) ∈ E then (1:ℝ) else 0 :=
      sum_le_sum fun j _ => hf j
    _ = S.card := by simp [S,Finset.sum_boole]
    _ ≤ (V.card : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(d+1))).mp ((mem_filter.mp hi).2 _ hd le_rfl)

/-- Absolute row and column sums of the retained edge in counting measure. -/
theorem masked_edge_absolute_sums (E D) (d u v : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hd : d+1 ∈ D)
    (A : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (hA : ∀ i j, |A i j| ≤ if (stepAtomIndex d u i,stepAtomIndex d v j) ∈ E then 1 else 0) :
    let s := retainedFibers (E.image Prod.swap) D d u v t₂
    let t := retainedFibers E D d v u t₁
    let M := maskProjection s * A * maskProjection t
    (∀ i, ∑ j, |M i j| ≤ t₂ * (2:ℝ)^(d+1)) ∧
      (∀ j, ∑ i, |M i j| ≤ t₁ * (2:ℝ)^(d+1)) := by
  intro s t M
  have entry (i j) : |M i j| ≤ if (stepAtomIndex d u i,stepAtomIndex d v j) ∈ E then 1 else 0 := by
    dsimp only [M]
    rw [maskProjection_apply]
    split
    · exact hA i j
    · split <;> norm_num
  have row (i) : ∑ j, ‖M i j‖ ≤ t₂ * (2:ℝ)^(d+1) := by
    by_cases hi : i ∈ s
    · apply retainedFiber_sum_le _ _ _ _ _ hd hi
      intro j
      simpa [Finset.mem_image,Prod.ext_iff] using entry i j
    · simpa [M,maskProjection_apply,hi] using (show 0 ≤ t₂ * (2:ℝ)^(d+1) by positivity)
  have col (j) : ∑ i, ‖M i j‖ ≤ t₁ * (2:ℝ)^(d+1) := by
    by_cases hj : j ∈ t
    · exact retainedFiber_sum_le _ _ _ _ _ hd hj (fun i => M i j) (fun i => entry i j)
    · simpa [M,maskProjection_apply,hj] using (show 0 ≤ t₁ * (2:ℝ)^(d+1) by positivity)
  exact ⟨row,col⟩

/-- Row and column tests give the sharp Schur constant on the normalized
masked edge of a dyadic square. -/
theorem masked_edge_opNorm (E D) (d u v : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hd : d+1 ∈ D)
    (A : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (hA : ∀ i j, |A i j| ≤ if (stepAtomIndex d u i,stepAtomIndex d v j) ∈ E then 1 else 0) :
    let s := retainedFibers (E.image Prod.swap) D d u v t₂
    let t := retainedFibers E D d v u t₁
    let w := ((2:ℝ)^(d+1))⁻¹
    let a := (8 * Real.sqrt (t₁*t₂))⁻¹
    ‖(w*a) • (maskProjection s * A * maskProjection t)‖ ≤ 1/8 := by
  intro s t w a
  let M := maskProjection s * A * maskProjection t
  obtain ⟨row,col⟩ := masked_edge_absolute_sums E D d u v ht₁ ht₂ hd A hA
  have hs := M.l2_opNorm_le_sqrt_row_mul_col (by positivity) (by positivity) row col
  change ‖(w*a) • M‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ w*a by dsimp [w,a]; positivity)]
  calc
    _ ≤ w*a * Real.sqrt ((t₂*2^(d+1))*(t₁*2^(d+1))) :=
      mul_le_mul_of_nonneg_left hs (by dsimp [w,a]; positivity)
    _ = _ := by
      rw [show t₂*(2:ℝ)^(d+1)*(t₁*2^(d+1)) = (t₁*t₂)*((2:ℝ)^(d+1))^2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      dsimp only [w,a]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (mul_pos ht₁ ht₂))]

/-- Absolute row and column mass of an old child edge, with both
thresholds inherited from its parent. -/
theorem child_edge_absolute_sums (d : ℕ) (u v : Bool)
    (A : Matrix (SignedIndex d) (SignedIndex d) ℝ) {r c : ℝ}
    (hr : ∀ i, ∑ j, |A i j| ≤ r) (hc : ∀ j, ∑ i, |A i j| ≤ c) :
    let B := halfMultiplier d u * A * halfMultiplier d v
    (∀ i, ∑ j, |B i j| ≤ 2*r) ∧ (∀ j, ∑ i, |B i j| ≤ 2*c) := by
  intro B
  have entry i j : |B i j| ≤ 2*|A i j| := by
    dsimp only [B]
    rw [child_edge_apply]
    split <;> simp [abs_mul,abs_nonneg]
  exact ⟨fun i => (sum_le_sum fun j _ => entry i j).trans (by rw [← mul_sum]; gcongr; exact hr i),
    fun j => (sum_le_sum fun i _ => entry i j).trans (by rw [← mul_sum]; gcongr; exact hc j)⟩

/-- On a child with the parent's mask, the probability-normalized edge
has row mass at most twice the parent row threshold, and likewise for columns. -/
theorem old_child_masked_edge_absolute_sums (E D) (d u v : ℕ) (b₁ b₂ : Bool) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hd : d+1 ∈ D)
    (A : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (hA : ∀ i j, |A i j| ≤ if (stepAtomIndex d u i,stepAtomIndex d v j) ∈ E then 1 else 0) :
    let s := retainedFibers (E.image Prod.swap) D d u v t₂
    let t := retainedFibers E D d v u t₁
    let w := ((2:ℝ)^(d+1))⁻¹
    let a := (8 * Real.sqrt (t₁*t₂))⁻¹
    let J := halfMultiplier d b₁ * ((w*a) • (maskProjection s * A * maskProjection t)) *
      halfMultiplier d b₂
    (∀ i, ∑ j, |J i j| ≤ 2*a*t₂) ∧ (∀ j, ∑ i, |J i j| ≤ 2*a*t₁) := by
  intro s t w a J
  let M := maskProjection s * A * maskProjection t
  obtain ⟨row,col⟩ := masked_edge_absolute_sums E D d u v ht₁ ht₂ hd A hA
  have hwa : 0 ≤ w*a := by dsimp [w,a]; positivity
  have scale (q : ℝ) : (w*a)*(q*(2:ℝ)^(d+1)) = a*q := by
    dsimp [w]; field_simp
  have normalized {q : ℝ} (f : SignedIndex d → ℝ) (h : ∑ i, |f i| ≤ q*(2:ℝ)^(d+1)) :
      ∑ i, |w*a*f i| ≤ a*q := by
    simp only [abs_mul,abs_of_nonneg hwa,← mul_sum]
    exact (mul_le_mul_of_nonneg_left h hwa).trans_eq (scale q)
  simpa only [J,M,mul_assoc] using child_edge_absolute_sums d b₁ b₂ ((w*a) • M)
    (fun i => normalized (M i) (row i))
    (fun j => normalized (fun i => M i j) (col j))

/-- Doubling the weights on a child costs at most a factor of two in
operator norm, including when the parent mask is retained. -/
theorem child_edge_opNorm_le (d : ℕ) (u v : Bool)
    (A : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    ‖halfMultiplier d u * A * halfMultiplier d v‖ ≤ 2 * ‖A‖ := by
  have cap (b : Bool) : ‖halfMultiplier d b‖ ≤ Real.sqrt 2 := by
    rw [halfMultiplier, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    by_cases hi : i.1 = b <;> simp [hi,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_nonneg]
  calc
    _ ≤ ‖halfMultiplier d u * A‖ * ‖halfMultiplier d v‖ := norm_mul_le _ _
    _ ≤ (Real.sqrt 2 * ‖A‖) * Real.sqrt 2 := by
      gcongr
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (cap u) (norm_nonneg _))
      · exact cap v
    _ = _ := by rw [mul_right_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The support fine squares surviving every row and column test between
the current depth and the top of the truncation. -/
def retainedSquares (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (e : ℕ) (t₁ t₂ : ℝ) :=
  E.filter fun p => ∀ h ∈ D, e ≤ h →
    ((indexBlock h p.1 ∩ fiberSection E p.2).card : ℝ) / 2^h ≤ t₁ ∧
    ((indexBlock h p.2 ∩ fiberSection (E.image Prod.swap) p.1).card : ℝ) / 2^h ≤ t₂

/-- The global set of retained fine squares gives exactly the pair of local
coordinate projections on each tile. -/
theorem mem_retainedSquares_on (E D) (d u v : ℕ) (i j : SignedIndex d) (t₁ t₂ : ℝ) :
    (stepAtomIndex d u i, stepAtomIndex d v j) ∈ retainedSquares E D (d+1) t₁ t₂ ↔
    (stepAtomIndex d u i, stepAtomIndex d v j) ∈ E ∧
    i ∈ retainedFibers (E.image Prod.swap) D d u v t₂ ∧ j ∈ retainedFibers E D d v u t₁ := by
  have block (n : ℕ) (l : SignedIndex d) {h : ℕ} (hh : d+1 ≤ h) :
      indexBlock h (stepAtomIndex d n l) = indexBlock h (n*2^(d+1)) := by
    have he : stepAtomIndex d n l / 2^(d+1) = n*2^(d+1) / 2^(d+1) := by
      rw [stepAtomIndex_div, Nat.mul_div_cancel _ (by positivity)]
    simp only [indexBlock,div_pow_eq_at_ancestor hh he]
  simp only [retainedSquares,retainedFibers,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,fun z hz hh => block v j hh ▸ (h z hz hh).2,
      fun z hz hh => block u i hh ▸ (h z hz hh).1⟩
  · rintro ⟨he,hr,hc⟩
    refine ⟨he,fun z hz hh => ?_⟩
    rw [block u i hh,block v j hh]
    exact ⟨hc z hz hh,hr z hz hh⟩

theorem retainedSquares_mono (E D) (t₁ t₂ : ℝ) : Monotone (fun e => retainedSquares E D e t₁ t₂) := by
  intro e f hef p hp
  obtain ⟨he,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨he,fun z hz hh => h z hz (hef.trans hh)⟩

/-- Successive mask changes discard disjoint portions of the original support.
Their total physical area is bounded by that of the support at the fine level. -/
theorem discarded_mask_area_le (m : ℤ) (E D) (t₁ t₂ : ℝ) (b N : ℕ) :
    let R := fun i => retainedSquares E D (b+i) t₁ t₂
    ∑ i ∈ range N, μ2 (squareUnion m (R (i+1) \ R i)) ≤ μ2 (squareUnion m E) := by
  intro R
  have hm : Monotone R := fun i j h => retainedSquares_mono E D t₁ t₂ (Nat.add_le_add_left h b)
  have hn : ∑ i ∈ range N, (R (i+1) \ R i).card ≤ E.card := by
    simp_rw [card_sdiff_of_subset (hm (Nat.le_succ _))]
    rw [sum_range_tsub (fun i j h => card_le_card (hm h)) N]
    exact (Nat.sub_le ..).trans (card_le_card (filter_subset ..))
  simp only [squareUnion_measure]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← sum_mul, ← Nat.cast_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))

/-- The squared Hilbert–Schmidt norm of an atom matrix for a bounded kernel,
with probability weight on each atom. -/
theorem bounded_edge_trace_gram (d : ℕ) (B : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) (t : ℝ) :
    let V := (t / (2:ℝ)^(d+1)) • B
    (V * Vᵀ).trace ≤ t^2 := by
  intro V
  have card : Fintype.card (SignedIndex d) = 2^(d+1) := by
    simp [SignedIndex,pow_succ,Nat.mul_comm]
  simp only [V,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ _i : SignedIndex d, ∑ _j : SignedIndex d, (t / (2:ℝ)^(d+1))^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hsq : (B i j)^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
      calc
        _ = (t / (2:ℝ)^(d+1))^2 * (B i j)^2 := by ring
        _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hsq
    _ = _ := by simp [card,nsmul_eq_mul]; field_simp

/-- On the fine grid the change in each masked amplitude and its square are
controlled by the indicator of the exact discarded support. -/
theorem masked_value_change (E D) (t₁ t₂ : ℝ) (b : ℕ) (p : ℕ × ℕ)
    {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ 1) :
    let R := fun e => retainedSquares E D e t₁ t₂
    let δ := (if p ∈ R (b+1) then a*x else 0) - (if p ∈ R b then a*x else 0)
    |δ| ≤ (if p ∈ R (b+1) \ R b then a else 0) ∧
      δ^2 ≤ (if p ∈ R (b+1) \ R b then a^2 else 0) := by
  intro R δ
  have hm : R b ⊆ R (b+1) := retainedSquares_mono E D t₁ t₂ (Nat.le_succ _)
  by_cases hb : p ∈ R b
  · simp [δ,hb,hm hb]
  by_cases hc : p ∈ R (b+1)
  · have h := mul_le_of_le_one_right ha hx
    have hsq := pow_le_pow_left₀ (abs_nonneg (a*x)) (show |a*x| ≤ a by
      rwa [abs_mul,abs_of_nonneg ha]) 2
    rw [sq_abs] at hsq
    simpa [δ,hb,hc,abs_mul,abs_of_nonneg ha] using And.intro h hsq
  · simp [δ,hb,hc]

end TimeFrequency.DyadicTriangularHilbert

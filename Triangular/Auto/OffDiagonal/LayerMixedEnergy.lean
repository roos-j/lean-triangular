module

public import Triangular.Auto.OffDiagonal.NativeChild
public import Triangular.Auto.OffDiagonal.ForestEnergy
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The new child matrix is the two-sided orthogonal compression of the old
one in the child's own atom basis. -/
theorem maskedGridEdge_tighten (d : ℕ) (q : Tile) (E D) (s t a : ℝ) (f : ℕ × ℕ → ℝ) :
    let rows := retainedFibers (E.image Prod.swap) D d q.second q.third t
    let cols := retainedFibers E D d q.third q.second s
    let J := maskedGridEdge d (d+2) q E D s t a f
    maskedGridEdge d (d+1) q E D s t a f = maskProjection rows * J * maskProjection cols := by
  intro rows cols J
  ext i j
  rw [maskProjection_apply]
  let p := projectedAtomPair 0 d q i j
  let R := fun e => retainedSquares E D e s t
  have test : p ∈ R (d+1) ↔ p ∈ E ∧ i ∈ rows ∧ j ∈ cols :=
    mem_retainedSquares_on E D d q.second q.third i j s t
  have mono : R (d+1) ⊆ R (d+2) := retainedSquares_mono E D s t (Nat.le_succ _)
  change _*(if p ∈ R (d+1) then f p else 0) =
    if i ∈ rows ∧ j ∈ cols then _*(if p ∈ R (d+2) then f p else 0) else 0
  by_cases hb : p ∈ R (d+1)
  · simp [hb,(test.mp hb).2,mono hb]
  · by_cases hg : i ∈ rows ∧ j ∈ cols
    · have ho : p ∉ R (d+2) := fun h => hb (test.mpr ⟨(filter_subset ..) h,hg⟩)
      simp [hb,hg,ho]
    · simp [hb,hg]

/-- With the doubled child probability weights, only discarded fine squares
contribute to the change of entries. -/
theorem maskedGridEdge_change (d : ℕ) (q : Tile) (E D) (s t a : ℝ) (ha : 0 ≤ a)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ 1) :
    let R := fun e => retainedSquares E D e s t
    let J := maskedGridEdge d (d+2) q E D s t a f
    let K := maskedGridEdge d (d+1) q E D s t a f
    ∀ i j, |(J-K) i j| ≤ if (i,j) ∈ localSupportAtoms 0 d q (R (d+2) \ R (d+1)) then
      ((2:ℝ)^(d+1))⁻¹*a else 0 := by
  intro R J K i j
  let p := projectedAtomPair 0 d q i j
  let w := ((2:ℝ)^(d+1))⁻¹
  have h := (masked_value_change E D s t (d+1) p ha (hf p)).1
  change |(if p ∈ R (d+2) then a*f p else 0) - (if p ∈ R (d+1) then a*f p else 0)| ≤ _ at h
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hh := mul_le_mul_of_nonneg_left h hw
  rw [← abs_of_nonneg hw,← abs_mul] at hh
  simpa only [J,K,Matrix.sub_apply,maskedGridEdge,gridEdge,localSupportAtoms,mem_filter,mem_univ,
    true_and,p,R,w,mul_sub,mul_ite,abs_of_nonneg hw,mul_zero,mul_assoc] using hh

/-- The other range Gram at either vertex has entries bounded by the child
atom weight times its density threshold. Coordinates are in physical order. -/
theorem gridEdge_domainGram_entry (v d q) {t : ℝ} (ht : 0 ≤ t) (g : ℕ × ℕ → ℝ)
    (hg : ∀ p, |g p| ≤ 1) :
    let L := (gridEdge v d q (√t) g)ᵀ
    ∀ i j, |(L*Lᵀ) i j| ≤ ((2:ℝ)^(d+1))⁻¹*t := by
  intro L
  refine abs_rangeGram_entry_le L ?_ ht ?_
  · have card : Fintype.card (SignedIndex d) = 2^(d+1) := by simp [SignedIndex,pow_succ,Nat.mul_comm]
    rw [card,Nat.cast_pow,Nat.cast_ofNat]; field_simp
  · intro i j
    change |(((2:ℝ)^(d+1))⁻¹*√t)*g _| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^(d+1))⁻¹*√t)]
    exact mul_le_of_le_one_right (by positivity) (hg _)

/-- The mixed energy on either endpoint of the masked edge. The Boolean
selects its column endpoint when true and its row endpoint when false. -/
def vertexMixedEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (column : Bool) (δ : ℝ)
    (J G : Matrix ι ι ℝ) :=
  mixedEnergy δ (if column then Jᵀ*J else J*Jᵀ) (Gᵀ*G)

theorem native_child_mixed_loss (column : Bool) (d : ℕ) (q : Tile) (a b : Bool) (E D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : d+2 ∈ D)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (g : ℕ × ℕ → ℝ) (hg : ∀ p, |g p| ≤ 1) :
    let c := q.child a b
    let gain := (8*√(s*t))⁻¹
    let J := maskedGridEdge d (d+2) c E D s t gain f
    let K := maskedGridEdge d (d+1) c E D s t gain f
    let G := gridEdge (if column then 1 else 2) d c (√(if column then s else t)) g
    let R := fun e => retainedSquares E D e s t
    vertexMixedEnergy column (s*t) J G - vertexMixedEnergy column (s*t) K G ≤
      (localSupportAtoms 0 d c (R (d+2) \ R (d+1))).card * (((2:ℝ)^(d+1))⁻¹)^2 := by
  intro c gain J K G R
  let U := localSupportAtoms 0 d c (R (d+2) \ R (d+1))
  let rows := retainedFibers (E.image Prod.swap) D d c.second c.third t
  let cols := retainedFibers E D d c.third c.second s
  have proj : K = maskProjection rows * J * maskProjection cols := maskedGridEdge_tighten ..
  have nn : 0 ≤ gain := by dsimp [gain]; positivity
  have hw : 0 ≤ ((2:ℝ)^(d+1))⁻¹ := by positivity
  have ch := maskedGridEdge_change d c E D s t gain nn f (fun p => (hf p).trans (by split <;> norm_num))
  have rc := native_child_masked_sums d q a b E D hs ht hd f hf
  change (∀ i, ∑ j, |J i j| ≤ 2*gain*t) ∧ (∀ j, ∑ i, |J i j| ≤ 2*gain*s) at rc
  change ∀ i j, |(J-K) i j| ≤ if (i,j) ∈ U then _ else 0 at ch
  have herm : (Gᵀ*G).IsHermitian := by simpa using isHermitian_conjTranspose_mul_self G
  cases column with
  | false =>
    have entry := gridEdge_domainGram_entry 2 d c ht.le g hg
    simp only [Matrix.transpose_transpose] at entry
    rw [proj] at ch ⊢
    exact mixedEnergy_loss_le_discarded_density rows cols J herm U hs ht hw entry rc.1 rc.2 ch
  | true =>
    let V := U.map (Equiv.prodComm _ _).toEmbedding
    have mem (i j : SignedIndex d) : (i,j) ∈ V ↔ (j,i) ∈ U := by simp [V]
    have pT : Kᵀ = maskProjection cols * Jᵀ * maskProjection rows := by
      rw [proj,Matrix.transpose_mul,Matrix.transpose_mul,← Matrix.mul_assoc]
      simp only [maskProjection,diagonal_transpose]
    have entry := gridEdge_domainGram_entry 1 d c hs.le g hg
    simp only [Matrix.transpose_transpose] at entry
    have diff (i j) : |(Jᵀ-maskProjection cols*Jᵀ*maskProjection rows) i j| ≤
        if (i,j) ∈ V then ((2:ℝ)^(d+1))⁻¹*gain else 0 := by
      rw [← pT]; simpa only [Matrix.sub_apply,Matrix.transpose_apply,mem] using ch j i
    have h := mixedEnergy_loss_le_discarded_density cols rows Jᵀ herm V ht hs hw entry
    rw [mul_comm t s] at h
    specialize h rc.2 rc.1 diff
    simpa only [← pT,transpose_transpose,V,card_map,vertexMixedEnergy,ite_true] using h

end TimeFrequency.DyadicTriangularHilbert

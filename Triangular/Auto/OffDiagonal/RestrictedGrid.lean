module

public import Triangular.Auto.OffDiagonal.GridPartial
public import Triangular.Auto.OffDiagonal.LayerSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Absolute Haar sum on an arbitrary finite collection of scale-tile pairs. -/
def partialGrid (m : ℤ) (P : Finset (ℤ × Tile)) (f g h : ℕ × ℕ → ℝ) :=
  ∑ x ∈ P, squareArea x.1 * |gridTriangle (x.1-m-1).toNat x.2 f g h|

theorem partialGrid_layers (m : ℤ) (P : Finset (ℤ × Tile)) (hm : ∀ x ∈ P, m < x.1)
    (n l : ℕ) (E G H : Finset (ℕ × ℕ))
    (ng : densityThreshold n * G.card ≤ E.card) (lh : densityThreshold l * H.card ≤ E.card)
    (f g h : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0) (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0) :
    partialGrid m P f g h ≤ 211001*((n:ℝ)+1)*(l+1)*((n:ℝ)+l+2)^2*(squareArea m*E.card) := by
  let N := P.sup fun x => (x.1-m-1).toNat
  let K := m+(0+N:ℕ)+1
  let P' := P.filter fun x => m+1 < x.1
  let F := fun (k : ℤ) q => |gridTriangle (k-m-1).toNat q f g h|
  have lev x (hx : x ∈ P') : K-N < x.1 ∧ x.1 ≤ K := by
    obtain ⟨hx,low⟩ := mem_filter.mp hx
    have up : (x.1-m-1).toNat ≤ N := le_sup (f := fun x : ℤ × Tile => (x.1-m-1).toNat) hx
    dsimp [K]; omega
  obtain ⟨roots,forest⟩ := partial_le_forest K N P' lev F fun _ _ => abs_nonneg _
  let D := range (N+2)
  have big := forest_density_layers m 0 N n l roots E G H D (fun j _ h => mem_range.mpr (by omega))
    ng lh f g h hf hg hh
  let Z := P.filter fun x => ¬ m+1 < x.1
  have zero x (hx : x ∈ Z) : x.1 = m+1 := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have := hm x hx; omega
  have rest : (∑ x ∈ Z, squareArea x.1*F x.1 x.2) =
      ∑ q ∈ Z.image Prod.snd, squareArea (m+1)*|gridTriangle 0 q f g h| := by
    rw [sum_image]
    · apply sum_congr rfl; intro x hx; simp [F,zero x hx]
    · intro a ha b hb eq; exact Prod.ext ((zero a ha).trans (zero b hb).symm) eq
  have one (U : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ) (hv : ∀ p, |v p| ≤ if p ∈ U then 1 else 0) p : |v p| ≤ 1 := by
    apply (hv p).trans; split <;> norm_num
  have term := gridTriangle_one_level m 0 (Z.image Prod.snd) E f g h hf (one G g hg) (one H h hh)
  simp only [Nat.cast_zero, add_zero] at term
  have bound := add_le_add (forest.trans big) (rest.trans_le term)
  have eq := sum_filter_add_sum_filter_not P (fun x => m+1<x.1) (fun x => squareArea x.1*F x.1 x.2)
  change (∑ x ∈ P', _) + (∑ x ∈ Z, _) = partialGrid m P f g h at eq
  rw [← eq]
  apply bound.trans
  have ha : 1 ≤ ((n:ℝ)+1)*(l+1)*((n:ℝ)+l+2)^2 := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le <;> simp
    · exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) l])
  nlinarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ squareArea m*E.card by unfold squareArea; positivity)]

/-- The logarithmic restricted estimate with the two individual area ratios
retained, as in the article's restricted estimates lemma. -/
theorem partialGrid_log (m : ℤ) (P : Finset (ℤ × Tile)) (hm : ∀ x ∈ P, m < x.1)
    (E G H : Finset (ℕ × ℕ)) (he : 0 < E.card) (eg : E.card ≤ G.card) (eh : E.card ≤ H.card)
    (f g h : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0) (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0) :
    let R := (G.card:ℝ)/E.card
    let S := (H.card:ℝ)/E.card
    partialGrid m P f g h ≤ (211001*1024)*(squareArea m*E.card)*
      Real.log (2*R)*Real.log (2*S)*(Real.log (2*R*S))^2 := by
  intro R S
  have pos : (0:ℝ) < E.card := by exact_mod_cast he
  have EG : (E.card:ℝ) ≤ G.card := by exact_mod_cast eg
  have EH : (E.card:ℝ) ≤ H.card := by exact_mod_cast eh
  obtain ⟨n,ng,hn⟩ := exists_density_depth pos EG
  obtain ⟨l,lh,hl⟩ := exists_density_depth pos EH
  change (n:ℝ) ≤ 2*Real.log R+1 at hn
  change (l:ℝ) ≤ 2*Real.log S+1 at hl
  have hR : 1 ≤ R := (one_le_div pos).mpr EG
  have hS : 1 ≤ S := (one_le_div pos).mpr EH
  have r := Real.log_nonneg hR
  have s := Real.log_nonneg hS
  have logR := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (zero_lt_one.trans_le hR).ne'
  have logS := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (zero_lt_one.trans_le hS).ne'
  have logRS := Real.log_mul (mul_ne_zero (by norm_num : (2:ℝ)≠0) (zero_lt_one.trans_le hR).ne')
    (zero_lt_one.trans_le hS).ne'
  have big := partialGrid_layers m P hm n l E G H ng lh f g h hf hg hh
  apply big.trans
  have a : (n:ℝ)+1 ≤ 4*Real.log (2*R) := by rw [logR]; linarith [Real.log_two_gt_d9]
  have b : (l:ℝ)+1 ≤ 4*Real.log (2*S) := by rw [logS]; linarith [Real.log_two_gt_d9]
  have v : (n:ℝ)+l+2 ≤ 8*Real.log (2*R*S) := by rw [logRS,logR]; linarith [Real.log_two_gt_d9]
  have counts := mul_le_mul a b (by positivity) ((show 0 ≤ (n:ℝ)+1 by positivity).trans a)
  have logprod := mul_le_mul counts (pow_le_pow_left₀ (by positivity) v 2) (sq_nonneg _)
    ((show 0 ≤ ((n:ℝ)+1)*(l+1) by positivity).trans counts)
  linear_combination (mul_le_mul_of_nonneg_right logprod
    (show 0 ≤ 211001*(squareArea m*E.card) by unfold squareArea; positivity))

end TimeFrequency.DyadicTriangularHilbert

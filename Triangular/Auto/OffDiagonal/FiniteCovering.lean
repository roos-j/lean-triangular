module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

public section

namespace Finset

/-- A family of finite sets which are pairwise nested or disjoint satisfies the
weak `(1,1)` covering estimate with constant one for indicator functions. -/
theorem card_biUnion_le_of_nested_or_disjoint {ι : Type*} [DecidableEq ι]
    (cells : Finset (Finset ι)) (E : Finset ι) {threshold : ℝ}
    (lam : ∀ a ∈ cells, ∀ b ∈ cells, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b)
    (dense : ∀ a ∈ cells, threshold * a.card ≤ (a ∩ E).card) :
    threshold * (cells.biUnion id).card ≤ E.card := by
  classical
  let tops := cells.filter fun a => Maximal (· ∈ cells) a
  have maximal {a} (h : a ∈ tops) : Maximal (· ∈ cells) a := (mem_filter.mp h).2
  have disj : (tops : Set (Finset ι)).Pairwise (fun a b => Disjoint a b) := by
    intro a ha b hb hne
    rcases lam a (maximal ha).1 b (maximal hb).1 with h|h|h
    · exact (hne (le_antisymm h ((maximal ha).2 (maximal hb).1 h))).elim
    · exact (hne (le_antisymm ((maximal hb).2 (maximal ha).1 h) h)).elim
    · exact h
  have eqn : cells.biUnion id = tops.biUnion id := by
    ext i
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨a,ha,hi⟩
      obtain ⟨b,hab,hb⟩ := cells.exists_le_maximal ha
      exact ⟨b,mem_filter.mpr ⟨hb.1,hb⟩,hab hi⟩
    · rintro ⟨b,hb,hi⟩; exact ⟨b,(maximal hb).1,hi⟩
  have hd : (tops : Set (Finset ι)).Pairwise (fun a b => Disjoint (a ∩ E) (b ∩ E)) :=
    fun a ha b hb hn => (disj ha hb hn).mono inter_subset_left inter_subset_left
  have sub : tops.biUnion (fun a => a ∩ E) ⊆ E := by
    intro i hi
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp ha).2
  rw [eqn,card_biUnion (t := id) disj,Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ a ∈ tops, ((a ∩ E).card : ℝ) := sum_le_sum fun a ha => dense _ (maximal ha).1
    _ = ((tops.biUnion (fun a => a ∩ E)).card : ℝ) := by rw [card_biUnion hd,Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast card_le_card sub

end Finset

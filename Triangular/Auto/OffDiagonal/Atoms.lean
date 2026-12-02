module

public import Triangular.Auto.OffDiagonal.Haar
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Atom number `i` in the subdivision of interval `n` into `2^d` pieces,
with `m` the fine level. -/
noncomputable def atom (m : ℤ) (d n : ℕ) (i : Fin (2 ^ d)) : Set ℝ :=
  interval m (n * 2 ^ d + i)

theorem atom_partition (m : ℤ) (d n : ℕ) :
    (⋃ i, atom m d n i) = interval (m + d) n := by
  let N := 2 ^ d
  let a (j : ℕ) : ℝ := 2 ^ m * ((n : ℝ) * (2 : ℝ) ^ d + j)
  have ha : Monotone a := fun i j hij => by
    dsimp [a]
    gcongr
  have hatom (i : Fin N) : atom m d n i = Ico (a i) (a (i + 1)) := by
    dsimp [atom, interval, a, N]
    push_cast
    congr 1; ring
  have hparent : interval (m + d) n = Ico (a 0) (a N) := by
    dsimp [interval, a, N]
    push_cast
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [zpow_natCast]
    congr 1 <;> ring
  rw [hparent]
  apply Subset.antisymm
  · refine iUnion_subset fun i => ?_
    rw [hatom]
    exact Ico_subset_Ico (ha (Nat.zero_le _)) (ha i.isLt)
  · intro x hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico N a hx)
    exact mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, by rwa [hatom]⟩

theorem atom_pairwiseDisjoint (m : ℤ) (d n : ℕ) :
    Pairwise (fun i j => Disjoint (atom m d n i) (atom m d n j)) := by
  have aux {i j : Fin (2 ^ d)} (h : i < j) : Disjoint (atom m d n i) (atom m d n j) := by
    refine Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hy.1) (hx.2.trans_le ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show n * 2 ^ d + i.val + 1 ≤ n * 2 ^ d + j.val by omega)
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact aux h
  · exact (aux h).symm

theorem halfLine_atom (m : ℤ) (d n : ℕ) (i : Fin (2 ^ d)) :
    μ1 (atom m d n i) = ENNReal.ofReal (2 ^ m) := halfLine_interval _ _

/-- Indexing fine atoms by their half of the parent records the Haar sign. -/
abbrev SignedIndex (d : ℕ) := Bool × Fin (2 ^ d)

noncomputable def signedAtom (m : ℤ) (d n : ℕ) (i : SignedIndex d) :=
  atom m d (2 * n + i.1.toNat) i.2

def haarSign (b : Bool) : ℝ := if b then -1 else 1

theorem signedAtom_subset_half (m : ℤ) (d n : ℕ) (i : SignedIndex d) :
    signedAtom m d n i ⊆ interval (m + d) (2 * n + i.1.toNat) := by
  rw [← atom_partition]
  exact subset_iUnion _ i.2

theorem haar_on_signedAtom {m : ℤ} {d n : ℕ} {i : SignedIndex d} {x : ℝ}
    (hx : x ∈ signedAtom m d n i) :
    haar (m + d + 1) n x = haarSign i.1 := by
  have hh := signedAtom_subset_half m d n i hx
  have hd := disjoint_interval_halves (m + d + 1) n
  simp only [add_sub_cancel_right] at hd
  rcases i with ⟨b,i⟩
  cases b <;> simp [haar, haarSign] at hh ⊢
  · simp [hh, Set.disjoint_left.mp hd hh]
  · simp [hh, Set.disjoint_right.mp hd hh]

theorem signedAtom_partition (m : ℤ) (d n : ℕ) :
    (⋃ i, signedAtom m d n i) = interval (m + d + 1) n := by
  rw [← interval_halves]
  simp only [add_sub_cancel_right, ← atom_partition m d]
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨⟨b,i⟩,hi⟩
    cases b
    · exact Or.inl ⟨i, by simpa [signedAtom] using hi⟩
    · exact Or.inr ⟨i, by simpa [signedAtom] using hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨(false,i), by simpa [signedAtom] using hi⟩
    · exact ⟨(true,i), by simpa [signedAtom] using hi⟩

theorem signedAtom_pairwiseDisjoint (m : ℤ) (d n : ℕ) :
    Pairwise (fun i j => Disjoint (signedAtom m d n i) (signedAtom m d n j)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ hij
  by_cases hab : a = b
  · subst b
    exact atom_pairwiseDisjoint m d _ (fun h => hij (Prod.ext rfl h))
  · apply Disjoint.mono (signedAtom_subset_half ..) (signedAtom_subset_half ..)
    have hd := disjoint_interval_halves (m + d + 1) n
    cases a <;> cases b <;> simp_all [disjoint_comm]

end TimeFrequency.DyadicTriangularHilbert

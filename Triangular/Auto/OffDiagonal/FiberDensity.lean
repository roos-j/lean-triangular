module

public import Triangular.Auto.OffDiagonal.RefineStep
public import Triangular.Auto.OffDiagonal.FiniteCovering
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Fine interval indices sharing the depth-`d` ancestor of `x`. -/
def indexBlock (d x : ℕ) := Finset.Ico (x/2^d*2^d) ((x/2^d+1)*2^d)

theorem mem_indexBlock {d x z : ℕ} : z ∈ indexBlock d x ↔ z/2^d = x/2^d := by
  rw [indexBlock,Finset.mem_Ico,Nat.div_eq_iff (by positivity : 0 < 2^d),Nat.add_mul]
  have hp : 0 < 2^d := by positivity
  omega

theorem card_indexBlock (d x : ℕ) : (indexBlock d x).card = 2^d := by
  simp [indexBlock,Nat.add_mul]

private theorem block_nested {d e x y z : ℕ} (h : d ≤ e)
    (hx : z ∈ indexBlock d x) (hy : z ∈ indexBlock e y) : indexBlock d x ⊆ indexBlock e y := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  intro t ht
  rw [mem_indexBlock] at hx hy ht ⊢
  rw [pow_add,← Nat.div_div_eq_div_mul,ht,← hx,Nat.div_div_eq_div_mul,← pow_add,hy]

private theorem blocks_laminar (d e x y : ℕ) :
    indexBlock d x ⊆ indexBlock e y ∨ indexBlock e y ⊆ indexBlock d x ∨
      Disjoint (indexBlock d x) (indexBlock e y) := by
  by_cases hd : Disjoint (indexBlock d x) (indexBlock e y)
  · exact .inr (.inr hd)
  obtain ⟨z,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
  rcases le_total d e with h|h
  · exact .inl (block_nested h hx hy)
  · exact .inr (.inl (block_nested h hy hx))

/-- A horizontal section of a finite set of fine square indices. -/
def fiberSection (E : Finset (ℕ × ℕ)) (y : ℕ) : Finset ℕ :=
  (E.filter fun i => i.2 = y).image Prod.fst

theorem mem_fiberSection {E : Finset (ℕ × ℕ)} {x y : ℕ} : x ∈ fiberSection E y ↔ (x,y) ∈ E := by
  simp only [fiberSection,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩,⟨h,rfl⟩,rfl⟩; exact h
  · exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

private theorem card_section (E : Finset (ℕ × ℕ)) (y : ℕ) :
    (fiberSection E y).card = (E.filter fun i => i.2=y).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

private theorem sum_sections (E : Finset (ℕ × ℕ)) (ys : Finset ℕ) :
    ∑ y ∈ ys, (fiberSection E y).card = (E.filter fun i => i.2 ∈ ys).card := by
  simp_rw [card_section]
  simp only [card_eq_sum_ones]
  exact sum_fiberwise_eq_sum_filter E ys Prod.snd (fun _ => (1:ℕ))

/-- The average on the source section in the ancestor whose index is the XOR of
the two target ancestor indices, as a function of the target fine square. -/
def fiberAverage (E : Finset (ℕ × ℕ)) (d : ℕ) (i : ℕ × ℕ) : ℝ :=
  ((indexBlock d (i.1 ^^^ i.2) ∩ fiberSection E i.2).card : ℝ) / (2:ℝ)^d

theorem fiberAverage_le_one (E : Finset (ℕ × ℕ)) (d : ℕ) (i : ℕ × ℕ) : fiberAverage E d i ≤ 1 := by
  rw [fiberAverage,div_le_iff₀ (by positivity),one_mul]
  have h := card_le_card (inter_subset_left (s₁ := indexBlock d (i.1 ^^^ i.2)) (s₂ := fiberSection E i.2))
  rw [card_indexBlock] at h
  exact_mod_cast h

/-- The level exceptional set obeys the sharp weak-`(1,1)` bound. Each tested
square may choose its own ancestor level. -/
theorem fiber_exceptional_card (E P : Finset (ℕ × ℕ)) {threshold : ℝ} (ht : 0 ≤ threshold)
    (hP : ∀ i ∈ P, ∃ d : ℕ, threshold ≤ fiberAverage E d i) : threshold * P.card ≤ E.card := by
  classical
  have row (y : ℕ) : threshold * (fiberSection P y).card ≤ (fiberSection E y).card := by
    let L := fiberSection P y
    let V := fiberSection E y
    have h (x : L) := hP (x.val,y) (mem_fiberSection.mp x.property)
    choose d hd using h
    let cells := (univ : Finset L).image (fun x => indexBlock (d x) (x.val ^^^ y))
    have lam : ∀ a ∈ cells, ∀ b ∈ cells, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp hb
      exact blocks_laminar ..
    have dense : ∀ a ∈ cells, threshold * a.card ≤ (a ∩ V).card := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      rw [card_indexBlock,Nat.cast_pow,Nat.cast_ofNat]
      exact (le_div_iff₀ (by positivity)).mp (hd x)
    have sub : L.image (fun x => x ^^^ y) ⊆ cells.biUnion id := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨x,hx⟩ : L)),mem_indexBlock.mpr rfl⟩
    have inj : Function.Injective (fun x : ℕ => x ^^^ y) := by
      intro x z h
      simpa [Nat.xor_assoc] using congrArg (fun n => n ^^^ y) h
    have le := card_le_card sub
    rw [card_image_of_injective _ inj] at le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) ht).trans
      (card_biUnion_le_of_nested_or_disjoint cells V lam dense)
  let ys := P.image Prod.snd
  have hp : ∑ y ∈ ys, (fiberSection P y).card = P.card := by
    rw [sum_sections, filter_eq_self.mpr (fun i hi => mem_image_of_mem _ hi)]
  rw [← hp,Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ y ∈ ys, ((fiberSection E y).card : ℝ) := sum_le_sum fun y _ => row y
    _ ≤ _ := by
      rw [← Nat.cast_sum,sum_sections]
      exact_mod_cast card_le_card (filter_subset _ _)

end TimeFrequency.DyadicTriangularHilbert

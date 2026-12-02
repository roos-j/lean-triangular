module

public import Triangular.Auto.OffDiagonal.GridPartial
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace Triangular

/-- Cyclically permute the three dyadic intervals of an admissible tile. -/
def Tile.cycle (q : Tile) : Tile := ⟨q.second,q.third⟩

@[simp] theorem Tile.cycle_third (q : Tile) : q.cycle.third = q.first := q.second_xor_third

theorem Tile.cycle_injective : Function.Injective Tile.cycle := by
  intro a b e
  have hf := congrArg Tile.third e
  have hs := congrArg Tile.first e
  cases a; cases b
  simp only [Tile.cycle_third] at hf
  exact Tile.mk.injEq .. |>.mpr ⟨hf,hs⟩

end Triangular

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem gridTriangle_cycle (d q f g h) :
    gridTriangle d q.cycle (g ∘ Prod.swap) (h ∘ Prod.swap) f = gridTriangle d q f g h := by
  unfold gridTriangle
  congr 1
  let F := fun (i j l : SignedIndex d) =>
    haarSign i.1 * haarSign j.1 * haarSign l.1 * f (projectedAtomPair 0 d q j l) *
      g (projectedAtomPair 1 d q i l) * h (projectedAtomPair 2 d q i j)
  calc
    _ = ∑ j, ∑ l, ∑ i, F i j l := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
      simp only [F,projectedAtomPair,Tile.projection,Equiv.coe_fn_mk,Tile.cycle_third,Function.comp_apply,Prod.swap_prod_mk]
      dsimp [Tile.cycle]; ring
    _ = ∑ j, ∑ i, ∑ l, F i j l := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem swap_bound (E : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) p :
    |(f ∘ Prod.swap) p| ≤ if p ∈ E.image Prod.swap then 1 else 0 := by
  have eq : p ∈ E.image Prod.swap ↔ p.swap ∈ E := by
    constructor
    · rintro hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; simpa using hq
    · intro hp; exact mem_image.mpr ⟨_,hp,Prod.swap_swap p⟩
  simpa only [eq,Function.comp_apply] using hf p.swap

end TimeFrequency.DyadicTriangularHilbert

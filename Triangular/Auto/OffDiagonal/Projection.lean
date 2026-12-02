module

public import Triangular.Auto.OffDiagonal.Geometry
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

namespace Triangular.Tile

/-- The three coordinate-plane projections of admissible triples, with inverses. -/
def projection : Fin 3 → Tile ≃ Nat × Nat
  | 0 => {
      toFun := fun q => (q.second, q.third)
      invFun := fun p => ⟨p.1 ^^^ p.2, p.1⟩
      left_inv := fun q => by simp
      right_inv := fun ⟨a, b⟩ => by simp [third, Nat.xor_comm a b, Nat.xor_assoc] }
  | 1 => {
      toFun := fun q => (q.first, q.third)
      invFun := fun p => ⟨p.1, p.1 ^^^ p.2⟩
      left_inv := fun q => by simp
      right_inv := fun ⟨a, b⟩ => by simp [third, ← Nat.xor_assoc] }
  | 2 => {
      toFun := fun q => (q.first, q.second)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem projection_parent (i : Fin 3) (q : Tile) :
    projection i q.parent = ((projection i q).1 / 2, (projection i q).2 / 2) := by
  match i with
  | 0 => exact Prod.ext rfl q.parent_third
  | 1 => exact Prod.ext rfl q.parent_third
  | 2 => rfl

/-- All tiles at the finer level are obtained exactly once by selecting a
parent tile and a pair of child bits. -/
def parentBitsEquiv : Tile ≃ Tile × Bool × Bool where
  toFun q := (q.parent, q.first % 2 == 1, q.second % 2 == 1)
  invFun p := p.1.child p.2.1 p.2.2
  left_inv := by
    intro q
    cases q with
    | mk a b =>
      simp only [parent, child, Tile.mk.injEq]
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all [Bool.toNat] <;> omega
  right_inv := by
    intro ⟨q, a, b⟩
    simp only [parent_child, Prod.mk.injEq, true_and]
    cases a <;> cases b <;> simp [child, Nat.add_mod]

end Triangular.Tile

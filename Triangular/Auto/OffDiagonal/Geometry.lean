module

public import Init.Data.Nat.Bitwise.Lemmas
public import Triangular.Defs

@[expose] public section

namespace Triangular.Tile

theorem admissible (q : Tile) : (q.first ^^^ q.second ^^^ q.third) = 0 := by
  simp [third]

@[simp] theorem second_xor_third (q : Tile) : q.second ^^^ q.third = q.first := by
  rw [third, Nat.xor_comm q.first, ← Nat.xor_assoc]
  simp

@[simp] theorem first_xor_third (q : Tile) : q.first ^^^ q.third = q.second := by
  rw [third, ← Nat.xor_assoc]
  simp

def parent (q : Tile) : Tile := ⟨q.first / 2, q.second / 2⟩

@[simp] theorem parent_third (q : Tile) : q.parent.third = q.third / 2 :=
  Nat.xor_div_two.symm

/-- Choose the halves of the first two intervals. The third half is forced. -/
def child (q : Tile) (a b : Bool) : Tile :=
  ⟨2 * q.first + a.toNat, 2 * q.second + b.toNat⟩

@[simp] theorem parent_child (q : Tile) (a b : Bool) : (q.child a b).parent = q := by
  cases q
  simp only [child, parent, Tile.mk.injEq]
  cases a <;> cases b <;> simp <;> omega

theorem child_third (q : Tile) (a b : Bool) :
    (q.child a b).third = 2 * q.third + (xor a b).toNat := by
  have hd := parent_third (q.child a b)
  rw [parent_child] at hd
  have hm := Nat.xor_mod_two_pow (a := (q.child a b).first) (b := (q.child a b).second)
    (n := 1)
  change (q.child a b).third % 2 = _ at hm
  cases a <;> cases b <;> simp [child, Nat.add_mod, Bool.xor, third, -Nat.xor_mod_two_eq_one] at * <;> omega

end Triangular.Tile

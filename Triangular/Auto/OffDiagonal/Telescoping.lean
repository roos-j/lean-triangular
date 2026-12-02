module

public import Triangular.Auto.OffDiagonal.Projection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Descendants at exactly the specified depth below a finite collection of roots. -/
def descendants (roots : Finset Tile) : ℕ → Finset Tile
  | 0 => roots
  | n + 1 => ((descendants roots n) ×ˢ (Finset.univ : Finset (Bool × Bool))).map
      Tile.parentBitsEquiv.symm.toEmbedding

theorem sum_descendants_succ (roots : Finset Tile) (n : ℕ) (f : Tile → ℝ) :
    ∑ q ∈ descendants roots (n + 1), f q =
      ∑ Q ∈ descendants roots n, ∑ b : Bool × Bool, f (Q.child b.1 b.2) := by
  simp only [descendants, Finset.sum_map, Finset.sum_product]
  rfl

noncomputable def squareArea (k : ℤ) : ℝ := (2 : ℝ) ^ (2 * k)

theorem squareArea_child (k : ℤ) : squareArea (k - 1) = squareArea k / 4 := by
  unfold squareArea
  rw [mul_sub, mul_one, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- The sum of the local energy increments equals the terminal mass minus the
root mass plus exactly the losses when the parent mask is replaced. Here
`old k q` is the energy on `q` evaluated with its parent mask. -/
theorem telescope_energy (K : ℤ) (roots : Finset Tile) (N : ℕ)
    (energy old : ℤ → Tile → ℝ) :
    let level := fun n : ℕ => K - n
    let mass := fun (f : ℤ → Tile → ℝ) (n : ℕ) =>
      squareArea (level n) * ∑ q ∈ descendants roots n, f (level n) q
    let gap := fun (k : ℤ) (Q : Tile) =>
      (∑ b : Bool × Bool, old (k-1) (Q.child b.1 b.2)) / 4 - energy k Q
    ∑ n ∈ Finset.range N, mass gap n =
      mass energy N - mass energy 0 +
        ∑ n ∈ Finset.range N, (mass old (n+1) - mass energy (n+1)) := by
  intro level mass gap
  have step (n : ℕ) : mass gap n = mass old (n+1) - mass energy n := by
    have hl : level (n + 1) = level n - 1 := by dsimp [level]; omega
    simp only [mass, gap, sum_descendants_succ, hl, squareArea_child,
      Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith [step n]

end TimeFrequency.DyadicTriangularHilbert

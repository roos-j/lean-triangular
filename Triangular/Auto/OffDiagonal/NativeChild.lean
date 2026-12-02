module

public import Triangular.Auto.OffDiagonal.LayerEdges
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The child's atoms in the parent basis. The outer bit selects the half,
and the child's own sign bit becomes the leading bit of the inner index. -/
def childAtomEmbedding (d : ℕ) (half : Bool) : SignedIndex d ↪ SignedIndex (d+1) where
  toFun i := (half, ⟨i.1.toNat*2^d + i.2.val, by
    have := i.2.isLt
    cases i.1 <;> simp_all [pow_succ] <;> omega⟩)
  inj' := by
    intro i j h
    apply stepAtomIndex_injective d 0
    simpa [stepAtomIndex] using congrArg (fun z : SignedIndex (d+1) => z.2.val) h

@[simp] theorem stepAtomIndex_child (d n : ℕ) (b : Bool) (i : SignedIndex d) :
    stepAtomIndex (d+1) n (childAtomEmbedding d b i) = stepAtomIndex d (2*n+b.toNat) i := by
  simp only [stepAtomIndex,childAtomEmbedding,Function.Embedding.coeFn_mk,pow_succ]
  ring

def projectionBits : Fin 3 → Bool → Bool → Bool × Bool
  | 0, a, b => (b, xor a b)
  | 1, a, b => (a, xor a b)
  | 2, a, b => (a, b)

theorem projectedAtomPair_child (v : Fin 3) (d : ℕ) (q : Tile) (a b : Bool) (i j : SignedIndex d) :
    let bits := projectionBits v a b
    projectedAtomPair v (d+1) q (childAtomEmbedding d bits.1 i) (childAtomEmbedding d bits.2 j) =
      projectedAtomPair v d (q.child a b) i j := by
  have first : (q.child a b).first = 2*q.first+a.toNat := rfl
  have second : (q.child a b).second = 2*q.second+b.toNat := rfl
  fin_cases v <;> simp [projectedAtomPair,Tile.projection,projectionBits,Tile.child_third,first,second]

/-- The probability-normalized native child edge is exactly the nonzero
rectangle of the parent's doubled child edge. It holds for any fixed fine-grid
kernel, in particular when the child uses its parent's mask. -/
theorem gridEdge_child (v : Fin 3) (d : ℕ) (q : Tile) (a b : Bool) (gain : ℝ) (f : ℕ × ℕ → ℝ) :
    let bits := projectionBits v a b
    let P := gridEdge v (d+1) q gain f
    gridEdge v d (q.child a b) gain f =
      (halfMultiplier (d+1) bits.1 * P * halfMultiplier (d+1) bits.2).submatrix
        (childAtomEmbedding d bits.1) (childAtomEmbedding d bits.2) := by
  intro bits P
  ext i j
  rw [Matrix.submatrix_apply,child_edge_apply]
  simp only [show (childAtomEmbedding d bits.1 i).1 = bits.1 from rfl,
    show (childAtomEmbedding d bits.2 j).1 = bits.2 from rfl, and_self,ite_true,P,gridEdge]
  rw [projectedAtomPair_child,pow_succ (2:ℝ) (d+1)]
  ring

private theorem sum_embedded_abs_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℝ) : ∑ i, |f (e i)| ≤ ∑ j, |f j| := by
  calc
    _ = ∑ j ∈ univ.map e, |f j| := (sum_map ..).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

/-- The old mask on the true child grid obeys the doubled parent row and
column thresholds. -/
theorem native_child_masked_sums (d : ℕ) (q : Tile) (a b : Bool) (E D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : d+1+1 ∈ D)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    let gain := (8*√(s*t))⁻¹
    let J := maskedGridEdge d (d+1+1) (q.child a b) E D s t gain f
    (∀ i, ∑ j, |J i j| ≤ 2*gain*t) ∧ (∀ j, ∑ i, |J i j| ≤ 2*gain*s) := by
  intro gain J
  let bits := projectionBits 0 a b
  let P := maskedGridEdge (d+1) (d+1+1) q E D s t gain f
  let W := halfMultiplier (d+1) bits.1 * P * halfMultiplier (d+1) bits.2
  have eq : J = W.submatrix (childAtomEmbedding d bits.1) (childAtomEmbedding d bits.2) :=
    gridEdge_child 0 d q a b gain _
  have bounds : (∀ i, ∑ j, |W i j| ≤ 2*gain*t) ∧ (∀ j, ∑ i, |W i j| ≤ 2*gain*s) := by
    dsimp only [W,P]
    rw [maskedGridEdge_eq_projections _ _ _ _ _ _ _ _ hf]
    exact old_child_masked_edge_absolute_sums E D (d+1) q.second q.third bits.1 bits.2
      hs ht hd _ (fun i j => hf _)
  rw [eq]
  constructor
  · intro i
    exact (sum_embedded_abs_le _ (W (childAtomEmbedding d bits.1 i))).trans (bounds.1 _)
  · intro j
    exact (sum_embedded_abs_le _ (fun i => W i (childAtomEmbedding d bits.2 j))).trans (bounds.2 _)

end TimeFrequency.DyadicTriangularHilbert

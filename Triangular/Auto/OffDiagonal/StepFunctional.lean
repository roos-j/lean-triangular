module

public import Triangular.Auto.OffDiagonal.StepInput

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

noncomputable section

def stepAtomIndex (d n : ℕ) (i : SignedIndex d) := (2*n+i.1.toNat)*2^d + i.2.val

def stepEdgeCoeff (s : Finset (ℕ × ℕ)) (d a b : ℕ) (i j : SignedIndex d) :=
  stepCoeff s (stepAtomIndex d a i, stepAtomIndex d b j)

private theorem on_edge (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) (d a b : ℕ) :
    OnAtomPairs m d a b (stepInput m s v) (Matrix.of fun i j => stepEdgeCoeff s d a b i j v) := by
  intro i j x y hx hy
  exact stepInput_on m s v (i := (stepAtomIndex d a i, stepAtomIndex d b j)) ⟨hx,hy⟩

/-- The local integral on step inputs as a trilinear functional of the atom values. -/
def stepLocalMap (m : ℤ) (s : Finset (ℕ × ℕ)) (d : ℕ) (q : Tile) :
    (s → ℝ) →ₗ[ℝ] (s → ℝ) →ₗ[ℝ] (s → ℝ) →ₗ[ℝ] ℝ :=
  ((2:ℝ)^(-(m+d+1)) * (2^m)^3) •
  ∑ i : SignedIndex d, ∑ j : SignedIndex d, ∑ k : SignedIndex d, (haarSign i.1 * haarSign j.1 * haarSign k.1) •
    (stepEdgeCoeff s d q.second q.third j k).smulRight
      ((stepEdgeCoeff s d q.first q.third i k).smulRight (stepEdgeCoeff s d q.first q.second i j))

theorem stepLocalMap_apply (m : ℤ) (s : Finset (ℕ × ℕ)) (d : ℕ) (q : Tile) (f g h : s → ℝ) :
    stepLocalMap m s d q f g h = localForm (m+d+1) q (stepInput m s f) (stepInput m s g)
      (stepInput m s h) := by
  rw [localForm_eq_atom_trace m d q _ _ _ _ _ _ (on_edge m s f d _ _) (on_edge m s g d _ _) (on_edge m s h d _ _), trace_triangle]
  simp only [stepLocalMap,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp only [Matrix.of_apply]
  ring

/-- Finite signed partial sums retain trilinearity in the three arrays. -/
def stepPartialMap (m : ℤ) (s : Finset (ℕ × ℕ)) (S : Finset ℤ) (u : Finset (S × Tile))
    (σ : S × Tile → ℝ) : (s → ℝ) →ₗ[ℝ] (s → ℝ) →ₗ[ℝ] (s → ℝ) →ₗ[ℝ] ℝ :=
  ∑ t ∈ u, σ t • stepLocalMap m s (t.1.val-m-1).toNat t.2

theorem stepPartialMap_apply (m : ℤ) (s : Finset (ℕ × ℕ)) (S : Finset ℤ)
    (hm : ∀ k ∈ S, m < k) (u : Finset (S × Tile)) (σ : S × Tile → ℝ) (f g h : s → ℝ) :
    stepPartialMap m s S u σ f g h = ∑ t ∈ u, σ t *
      localForm t.1.val t.2 (stepInput m s f) (stepInput m s g) (stepInput m s h) := by
  simp only [stepPartialMap, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, stepLocalMap_apply]
  apply sum_congr rfl
  intro t _
  have := hm t.1.val t.1.property
  rw [show m + ((t.1.val - m - 1).toNat : ℤ) + 1 = t.1.val by omega]

theorem absoluteForm_eq_iSup_partial (S : Finset ℤ) (F G H : ℝ × ℝ → ℝ) :
    absoluteForm S F G H = ⨆ u : Finset (S × Tile), ENNReal.ofReal
      (∑ t ∈ u, |localForm t.1.val t.2 F G H|) := by
  have h : absoluteForm S F G H = ∑' t : S × Tile, ‖localForm t.1.val t.2 F G H‖ₑ := by
    rw [tsum_prod', tsum_fintype, absoluteForm, ← S.sum_attach]
    rfl
  rw [h,tsum_eq_iSup_sum]
  simp [ENNReal.ofReal_sum_of_nonneg,Real.eNorm_eq_ofReal_abs]

end
end TimeFrequency.DyadicTriangularHilbert

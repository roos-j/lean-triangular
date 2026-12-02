module

public import Triangular.Auto.OffDiagonal.Atoms
public import Triangular.Auto.OffDiagonal.Trace
import Triangular.Auto.OffDiagonal.IntegralFinitePartition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set MeasureTheory
open scoped ENNReal Matrix

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Values of a kernel on the atom rectangles of two coordinate intervals. -/
@[expose] def OnAtomPairs (m : ℤ) (d n₁ n₂ : ℕ) (F : ℝ × ℝ → ℝ)
    (W : Matrix (SignedIndex d) (SignedIndex d) ℝ) : Prop :=
  ∀ i j x y, x ∈ signedAtom m d n₁ i → y ∈ signedAtom m d n₂ j → F (x,y) = W i j

/-- At `d+1` levels above the common atom level, the integral defining the local
triangular form is the signed cyclic trace. Here the matrices contain the raw
kernel values, so the three atom lengths occur outside the trace. -/
theorem localForm_eq_atom_trace (m : ℤ) (d : ℕ) (q : Tile)
    (F₀ F₁ F₂ : ℝ × ℝ → ℝ) (W₀ W₁ W₂ : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (h₀ : OnAtomPairs m d q.second q.third F₀ W₀)
    (h₁ : OnAtomPairs m d q.first q.third F₁ W₁)
    (h₂ : OnAtomPairs m d q.first q.second F₂ W₂) :
    let k := m + d + 1
    let D : Matrix (SignedIndex d) (SignedIndex d) ℝ := Matrix.diagonal (fun i => haarSign i.1)
    localForm k q F₀ F₁ F₂ = 2 ^ (-k) * (2 ^ m : ℝ) ^ 3 *
      (D * W₂ * D * W₀ * D * W₁ᵀ).trace := by
  intro k D
  let : SFinite μ1 := by unfold μ1; infer_instance
  let A := signedAtom m d
  let cell (u : SignedIndex d × SignedIndex d × SignedIndex d) :=
    A q.first u.1 ×ˢ (A q.second u.2.1 ×ˢ A q.third u.2.2)
  have hmeas u : MeasurableSet (cell u) :=
    measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)
  have mass u : μ3 (cell u) = ENNReal.ofReal (2 ^ m) *
      (ENNReal.ofReal (2 ^ m) * ENNReal.ofReal (2 ^ m)) := by
    simp only [μ3, μ2, cell, Measure.prod_prod, A, signedAtom, halfLine_atom]
  have disj : Pairwise fun u v => Disjoint (cell u) (cell v) := by
    intro u v huv
    by_cases h : u.1 = v.1
    · by_cases h' : u.2.1 = v.2.1
      · exact disjoint_prod.mpr (.inr (disjoint_prod.mpr (.inr
          (signedAtom_pairwiseDisjoint _ _ _ (fun h'' => huv (Prod.ext h (Prod.ext h' h'')))))))
      · exact disjoint_prod.mpr (.inr (disjoint_prod.mpr (.inl (signedAtom_pairwiseDisjoint _ _ _ h'))))
    · exact disjoint_prod.mpr (.inl (signedAtom_pairwiseDisjoint _ _ _ h))
  let val (u : SignedIndex d × SignedIndex d × SignedIndex d) :=
    haarSign u.1.1 * haarSign u.2.1.1 * haarSign u.2.2.1 *
      W₀ u.2.1 u.2.2 * W₁ u.1 u.2.2 * W₂ u.1 u.2.1
  have hex {n : ℕ} {x : ℝ} (hx : haar k n x ≠ 0) : ∃ i, x ∈ A n i := by
    apply mem_iUnion.mp
    rw [show (⋃ i, A n i) = interval k n from signedAtom_partition ..]
    by_contra hn
    have hh := abs_haar k n x
    simp [hn, hx] at hh
  unfold localForm
  rw [integral_eq_sum_of_eqOn_cells μ3 cell val _ hmeas (by intro u; rw [mass]; finiteness) disj]
  · unfold D
    rw [trace_triangle]
    simp only [Fintype.sum_prod_type, Measure.real, mass, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ (2 : ℝ) ^ m by positivity), smul_eq_mul, val,
      ← Finset.mul_sum]
    ring
  · intro u x hx
    obtain ⟨hx₀,hx₁,hx₂⟩ := hx
    change _ * _ * _ * (_ * _ * _) = _
    rw [haar_on_signedAtom hx₀, haar_on_signedAtom hx₁, haar_on_signedAtom hx₂,
      h₀ _ _ _ _ hx₁ hx₂, h₁ _ _ _ _ hx₀ hx₂, h₂ _ _ _ _ hx₀ hx₁]
    dsimp [val]
    ring
  · intro x hx
    by_cases h₀ : haar k q.first x.1 = 0
    · simp [h₀]
    by_cases h₁ : haar k q.second x.2.1 = 0
    · simp [h₁]
    by_cases h₂ : haar k q.third x.2.2 = 0
    · simp [h₂]
    obtain ⟨i,hi⟩ := hex h₀
    obtain ⟨j,hj⟩ := hex h₁
    obtain ⟨l,hl⟩ := hex h₂
    exact (hx (i,j,l) ⟨hi,hj,hl⟩).elim

/-- Matrix representation with the atom probability weights inside the edge matrices.
The outside factor is the area of a projected square. -/
theorem localForm_eq_weighted_trace (m : ℤ) (d : ℕ) (q : Tile)
    (F₀ F₁ F₂ : ℝ × ℝ → ℝ) (W₀ W₁ W₂ : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (h₀ : OnAtomPairs m d q.second q.third F₀ W₀)
    (h₁ : OnAtomPairs m d q.first q.third F₁ W₁)
    (h₂ : OnAtomPairs m d q.first q.second F₂ W₂) :
    let k := m + d + 1
    let w := (2 : ℝ) ^ (m - k)
    let D : Matrix (SignedIndex d) (SignedIndex d) ℝ := Matrix.diagonal (fun i => haarSign i.1)
    localForm k q F₀ F₁ F₂ = 2 ^ (2 * k) *
      (D * (w • W₂) * D * (w • W₀) * D * (w • W₁)ᵀ).trace := by
  intro k w D
  rw [localForm_eq_atom_trace m d q _ _ _ _ _ _ h₀ h₁ h₂]
  change 2 ^ (-k) * (2 ^ m : ℝ) ^ 3 * _ = _
  simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  simp only [w, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, two_mul,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  dsimp only [D]
  field_simp

/-- The Hilbert–Schmidt square of a probability-normalized kernel matrix is
the average of the squared kernel over the corresponding dyadic square. -/
theorem trace_gram_eq_square_average (m : ℤ) (d n₁ n₂ : ℕ)
    (F : ℝ × ℝ → ℝ) (W : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (hF : OnAtomPairs m d n₁ n₂ F W) :
    let k := m + d + 1
    let V := ((2 : ℝ) ^ (m - k)) • W
    (V * Vᵀ).trace = ((2 ^ k : ℝ)⁻¹) ^ 2 *
      ∫ x in interval k n₁ ×ˢ interval k n₂, F x ^ 2 ∂μ2 := by
  intro k V
  let : SFinite μ1 := by unfold μ1; infer_instance
  let Q := interval k n₁ ×ˢ interval k n₂
  let cell (u : SignedIndex d × SignedIndex d) := signedAtom m d n₁ u.1 ×ˢ signedAtom m d n₂ u.2
  have hm (u) : μ2 (cell u) = ENNReal.ofReal (2 ^ m) * ENNReal.ofReal (2 ^ m) := by
    simp only [μ2, cell, Measure.prod_prod, signedAtom, halfLine_atom]
  have hQ : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  rw [← integral_indicator hQ]
  rw [integral_eq_sum_of_eqOn_cells μ2 cell (fun u => W u.1 u.2 ^ 2) _
    (fun _ => measurableSet_Ico.prod measurableSet_Ico)
    (fun u => by rw [hm]; finiteness)]
  · simp only [V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Measure.real, hm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ (2 : ℝ) ^ m by positivity), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro u v huv
    by_cases h : u.1 = v.1
    · exact disjoint_prod.mpr (.inr (signedAtom_pairwiseDisjoint _ _ _ (fun h' => huv (Prod.ext h h'))))
    · exact disjoint_prod.mpr (.inl (signedAtom_pairwiseDisjoint _ _ _ h))
  · intro u x hx
    have hp (n) (i : SignedIndex d) : signedAtom m d n i ⊆ interval k n := by
      rw [← signedAtom_partition m d n]
      exact subset_iUnion _ _
    rw [indicator_of_mem (show x ∈ Q from ⟨hp _ _ hx.1, hp _ _ hx.2⟩)]
    exact congrArg (· ^ 2) (hF _ _ _ _ hx.1 hx.2)
  · intro x hx
    apply indicator_of_notMem
    intro h
    obtain ⟨h₁,h₂⟩ := h
    rw [← signedAtom_partition m d n₁] at h₁
    rw [← signedAtom_partition m d n₂] at h₂
    obtain ⟨i,hi⟩ := mem_iUnion.mp h₁
    obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
    exact hx (i,j) ⟨hi,hj⟩

end TimeFrequency.DyadicTriangularHilbert

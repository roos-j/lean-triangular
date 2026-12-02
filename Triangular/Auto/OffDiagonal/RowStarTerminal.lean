module

public import Triangular.Auto.OffDiagonal.PhysicalGap
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

/-- Spectral energy of a row star in its central coordinate space. This
formula also applies to a star with the two incident edges in reversed order. -/
theorem rowEnergy_fromCols {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (J : Matrix ι κ ℝ) (L : Matrix ι ν ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    rowEnergy f (fromCols J L) = (cfc f (J*Jᵀ + L*Lᵀ)).trace := by
  simpa only [rowEnergy,conjTranspose_eq_transpose_of_trivial,transpose_fromCols,fromCols_mul_fromRows]
    using trace_cfc_conjTranspose_mul_eq (fromCols J L) f hf

/-- Removing the padded sibling atoms on the children preserves every
row-star energy used in the high- and low-singular-value estimates. -/
theorem childRow_energy_eq_native (d : ℕ) (a b : Bool) (J L : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    rowEnergy f (childRow (d+1) a b J L) =
      rowEnergy f (fromCols (nativeHalfEdge d a b J) (nativeHalfEdge d a (xor a b) L)) := by
  let e := childSumEquiv d a
  let X := childRangeGram (d+1) a b J
  let Y := childRangeGram (d+1) a (xor a b) L
  let J' := nativeHalfEdge d a b J
  let L' := nativeHalfEdge d a (xor a b) L
  rw [childRow,rowEnergy_fromCols _ _ f hf,rowEnergy_fromCols _ _ f hf]
  change (cfc f (X+Y)).trace = (cfc f (J'*J'ᵀ + L'*L'ᵀ)).trace
  have tr : (cfc f (X+Y)).trace = (cfc f ((X+Y).submatrix e e)).trace := by
    rw [show cfc f ((X+Y).submatrix e e) = (cfc f (X+Y)).submatrix e e from cfc_reindex e.symm f (X+Y)]
    exact (e.sum_comp fun i => cfc f (X+Y) i i).symm
  have eq : (X+Y).submatrix e e = fromBlocks (J'*J'ᵀ+L'*L'ᵀ) 0 0 (0 : Matrix (SignedIndex d) _ ℝ) := by
    change X.submatrix e e + Y.submatrix e e = _
    rw [show X.submatrix e e = _ from childRangeGram_reorder d a b J,
      show Y.submatrix e e = _ from childRangeGram_reorder d a (xor a b) L,fromBlocks_add]
    simp [J',L']
  have herm (W : Matrix (SignedIndex d) (SignedIndex d) ℝ) : (W*Wᵀ).IsHermitian := by
    simpa using isHermitian_mul_conjTranspose_self W
  rw [tr,eq,cfc_fromBlocks_zero_zero ((herm J').add (herm L')) isHermitian_zero]
  simp [cfc_apply_zero,hf,Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_cfc_le_linear {X : Matrix ι ι ℝ} (ps : X.PosSemidef) (f : ℝ → ℝ)
    {c : ℝ} (hf : ∀ i, f (ps.1.eigenvalues i) ≤ c*ps.1.eigenvalues i) :
    (cfc f X).trace ≤ c*X.trace := by
  rw [ps.1.trace_cfc,ps.1.trace_eq_sum_eigenvalues,mul_sum]
  exact sum_le_sum fun i _ => hf i

theorem rowStar_small_terminal (J L : Matrix ι ι ℝ) :
    rowEnergy smallEnergy (fromCols J L) ≤ 2*((J*Jᵀ).trace+(L*Lᵀ).trace) := by
  rw [rowEnergy_fromCols _ _ _ smallEnergy_zero,← trace_add]
  have ps (W : Matrix ι ι ℝ) : (W*Wᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose W
  apply trace_cfc_le_linear ((ps J).add (ps L))
  intro i
  simpa using (smallEnergy_increment (le_refl (0:ℝ)) (((ps J).add (ps L)).eigenvalues_nonneg i)).2

theorem rowStar_entropy_terminal (J L : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hJ : ‖J‖ ≤ 1) (hL : ‖L‖ ≤ 1) :
    rowEnergy (entropyEnergy δ) (fromCols J L) ≤ Real.log (1+2/δ)*((J*Jᵀ).trace+(L*Lᵀ).trace) := by
  rw [rowEnergy_fromCols _ _ _ (entropyEnergy_zero δ),← trace_add]
  have ps (W : Matrix ι ι ℝ) : (W*Wᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose W
  have cap (W : Matrix ι ι ℝ) (hw : ‖W‖ ≤ 1) : W*Wᵀ ≤ (1:ℝ) • 1 :=
    W.mul_transpose_le_opNorm_sq.trans (smul_le_smul_of_nonneg_right (by
      nlinarith [mul_self_le_mul_self (norm_nonneg _) hw]) zero_le_one)
  have total := add_le_add (cap J hJ) (cap L hL)
  rw [← add_smul,one_add_one_eq_two] at total
  let h := (ps J).add (ps L)
  apply trace_cfc_le_linear h
  intro i
  apply (entropyEnergy_bounds hδ (h.eigenvalues_nonneg i)).2.trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (h.eigenvalues_nonneg i)
  apply Real.log_le_log (by have := h.eigenvalues_nonneg i; positivity)
  gcongr
  exact h.eigenvalues_le_of_le_smul_one total i

end TimeFrequency.DyadicTriangularHilbert

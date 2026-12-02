module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

public section

namespace Matrix

open scoped MatrixOrder InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered Hermitian matrices have coordinatewise ordered eigenvalues in the
common spectral enumeration used by the matrix functional calculus. -/
theorem IsHermitian.eigenvalues_mono {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hle : A ≤ B) (i : ι) : hA.eigenvalues i ≤ hB.eigenvalues i := by
  unfold IsHermitian.eigenvalues IsHermitian.eigenvalues₀
  apply LinearMap.IsSymmetric.eigenvalue_mono
  intro x
  have h := (isPositive_toEuclideanLin_iff.mpr (le_iff.mp hle)).re_inner_nonneg_left x
  simpa only [map_sub, LinearMap.sub_apply, inner_sub_left, sub_nonneg] using h

/-- A scalar one-sided Lipschitz bound controls the trace loss under a positive
semidefinite decrement, using only the interval containing the two spectra. -/
theorem trace_cfc_sub_bounds {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hle : A ≤ B) {M L : ℝ} (hmax : ∀ i, hB.isHermitian.eigenvalues i ≤ M)
    (f : ℝ → ℝ)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ M → 0 ≤ f y - f x ∧ f y - f x ≤ L * (y - x)) :
    0 ≤ (cfc f B).trace - (cfc f A).trace ∧
      (cfc f B).trace - (cfc f A).trace ≤ L * (B - A).trace := by
  have h (i : ι) := hf _ _ (hA.eigenvalues_nonneg i)
    (hA.isHermitian.eigenvalues_mono hB.isHermitian hle i) (hmax i)
  rw [hB.isHermitian.trace_cfc, hA.isHermitian.trace_cfc, trace_sub,
    hB.isHermitian.trace_eq_sum_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨Finset.sum_nonneg fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

end Matrix

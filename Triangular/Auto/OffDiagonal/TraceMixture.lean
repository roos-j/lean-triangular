module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

open MeasureTheory

namespace Matrix

/-- A spectral trace on a finite positive matrix commutes with pointwise
integrable mixtures. Only the scalar values on the nonnegative spectrum matter. -/
theorem PosSemidef.trace_cfc_mixture {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (K : α → ℝ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ x → Integrable (fun a => K a x) μ ∧ ∫ a, K a x ∂μ = f x) :
    Integrable (fun a => (cfc (K a) A).trace) μ ∧
      ∫ a, (cfc (K a) A).trace ∂μ = (cfc f A).trace := by
  simp only [hA.isHermitian.trace_cfc, RCLike.ofReal_real_eq_id, id_eq]
  have hi (i : ι) := hf _ (hA.eigenvalues_nonneg i)
  exact ⟨integrable_finsetSum _ (fun i _ => (hi i).1), by
    rw [integral_finsetSum _ (fun i _ => (hi i).1)]
    simp only [(hi _).2]⟩

/-- Spectral trace expansion with a fixed Hermitian multiplier. -/
theorem IsHermitian.trace_mul_cfc_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian) (g : ℝ → ℝ) :
    (M * cfc g A).trace = ∑ i, ∑ j, (hM.eigenvalues i *
      ‖inner ℝ (hM.eigenvectorBasis i) (hA.eigenvectorBasis j)‖ ^ 2) * g (hA.eigenvalues j) := by
  conv_lhs => arg 1; lhs; rw [← cfc_id ℝ M hM.isSelfAdjoint]
  rw [hM.trace_cfc_mul_cfc hA]
  simp only [id_eq, RCLike.ofReal_real_eq_id]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A fixed Hermitian multiplier may be inserted into an integrable spectral mixture.
No commutation between the multiplier and the spectral variable is needed. -/
theorem IsHermitian.trace_mul_cfc_mixture {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) {A M : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hM : M.IsHermitian) (K : α → ℝ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, Integrable (fun a => K a x) μ ∧ ∫ a, K a x ∂μ = f x) :
    Integrable (fun a => (M * cfc (K a) A).trace) μ ∧
      ∫ a, (M * cfc (K a) A).trace ∂μ = (M * cfc f A).trace := by
  let w (i j : ι) := hM.eigenvalues i *
    ‖inner ℝ (hM.eigenvectorBasis i) (hA.eigenvectorBasis j)‖ ^ 2
  have expan (g : ℝ → ℝ) : (M * cfc g A).trace = ∑ i, ∑ j, w i j * g (hA.eigenvalues j) :=
    hA.trace_mul_cfc_eq_sum hM g
  have h j := hf _ (hA.eigenvalues_mem_spectrum_real j)
  have ht i j := (h j).1.const_mul (w i j)
  have hs i := integrable_finsetSum Finset.univ (fun j _ => ht i j)
  simp only [expan]
  refine ⟨integrable_finsetSum _ (fun i _ => hs i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hs i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  simp only [integral_const_mul, (h _).2]

end Matrix

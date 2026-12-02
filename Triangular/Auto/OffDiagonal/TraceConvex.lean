module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.Spectrum

public section

open scoped InnerProductSpace
open Set

namespace Matrix

/-- Convex scalar functions on the half-line give convex spectral traces on the
cone of real positive semidefinite matrices. -/
theorem convexOn_trace_cfc_of_convexOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) :
    ConvexOn ℝ {A : Matrix ι ι ℝ | A.PosSemidef} (fun A => (cfc f A).trace) := by
  have hc : Convex ℝ {A : Matrix ι ι ℝ | A.PosSemidef} :=
    fun _ hA _ hB _ _ ha hb _ => (hA.smul ha).add (hB.smul hb)
  refine ⟨hc, ?_⟩
  intro A hA B hB a b ha hb hab
  let C := a • A + b • B
  have hp : C.PosSemidef := hc hA hB ha hb hab
  let e := hp.isHermitian.eigenvectorBasis
  let q (M : Matrix ι ι ℝ) (i : ι) := inner ℝ (M.toEuclideanLin (e i)) (e i)
  have diag (i : ι) : hp.isHermitian.eigenvalues i = a * q A i + b * q B i := by
    have he : q C i = hp.isHermitian.eigenvalues i := by
      simp [q, e, hp.isHermitian.toEuclideanLin_eigenvectorBasis,
        real_inner_smul_left]
    rw [← he]
    simp [q, C, map_add, map_smul, inner_add_left, real_inner_smul_left]
  have bound (M : Matrix ι ι ℝ) (hM : M.PosSemidef) :
      ∑ i, f (q M i) ≤ (cfc f M).trace := by
    let σ := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (β := ι)
    have hrange (i : Fin (Fintype.card ι)) : 0 ≤ hM.isHermitian.eigenvalues₀ i := by
      simpa [IsHermitian.eigenvalues, σ] using hM.eigenvalues_nonneg (σ.symm i)
    have ht := (isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).sum_map_re_inner_apply_self_le_sum_map_eigenvalues
      finrank_euclideanSpace e hf hrange
    rw [hM.isHermitian.trace_cfc]
    change (∑ i, f (q M i)) ≤ ∑ i : ι, f (hM.isHermitian.eigenvalues₀ (σ i))
    exact ht.trans_eq (σ.sum_comp (fun k => f (hM.isHermitian.eigenvalues₀ k))).symm
  change (cfc f C).trace ≤ _
  rw [hp.isHermitian.trace_cfc]
  calc
    _ ≤ ∑ i, (a * f (q A i) + b * f (q B i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [diag]
      exact hf.2 ((isPositive_toEuclideanLin_iff.mpr hA).re_inner_nonneg_left (e i))
        ((isPositive_toEuclideanLin_iff.mpr hB).re_inner_nonneg_left (e i)) ha hb hab
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (bound A hA) ha) (mul_le_mul_of_nonneg_left (bound B hB) hb)

end Matrix

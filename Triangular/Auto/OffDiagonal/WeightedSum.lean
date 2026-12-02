module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic

public section

open scoped ENNReal

/-- A finite sum of countable series with contractive scalar weights is bounded
by the extended sum of the norms of all terms. -/
theorem eNorm_sum_tsum_mul_le {ι κ 𝕂 : Type*} [NormedField 𝕂]
    (s : Finset ι) (c f : ι → κ → 𝕂) (hc : ∀ i ∈ s, ∀ j, ‖c i j‖ₑ ≤ 1) :
    ‖∑ i ∈ s, ∑' j, c i j * f i j‖ₑ ≤ ∑ i ∈ s, ∑' j, ‖f i j‖ₑ := by
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun j ↦ ?_)
  rw [eNorm_mul]
  exact (mul_le_mul_of_nonneg_right (hc i hi j) zero_le).trans_eq (one_mul _)

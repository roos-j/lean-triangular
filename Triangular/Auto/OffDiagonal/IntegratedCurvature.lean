module

public import Triangular.Auto.OffDiagonal.MixedCurvature
public import Triangular.Auto.OffDiagonal.CurvatureWeights
import Triangular.Auto.OffDiagonal.TraceMixture
import Mathlib.Tactic

public section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem rowGap_mixture {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (K : α → ℝ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ x → Integrable (fun a => K a x) μ ∧ ∫ a, K a x ∂μ = f x) :
    Integrable (fun a => rowGap d J L (K a)) μ ∧ ∫ a, rowGap d J L (K a) ∂μ = rowGap d J L f := by
  have hi {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix (SignedIndex d) ι ℝ) :
      Integrable (fun a => rowEnergy (K a) V) μ ∧ ∫ a, rowEnergy (K a) V ∂μ = rowEnergy f V := by
    simpa only [rowEnergy, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self V).trace_cfc_mixture μ K f hf
  have h₀ := hi (childRow d false false J L)
  have h₁ := hi (childRow d false true J L)
  have h₂ := hi (childRow d true false J L)
  have h₃ := hi (childRow d true true J L)
  have hp := hi (fromCols J L)
  have hs := ((h₀.1.add h₁.1).add h₂.1).add h₃.1
  refine ⟨(hs.div_const 4).sub hp.1, ?_⟩
  unfold rowGap
  let e₀ := fun a => rowEnergy (K a) (childRow d false false J L)
  let e₁ := fun a => rowEnergy (K a) (childRow d false true J L)
  let e₂ := fun a => rowEnergy (K a) (childRow d true false J L)
  let e₃ := fun a => rowEnergy (K a) (childRow d true true J L)
  change (∫ a, (e₀ + e₁ + e₂ + e₃) a / 4 - rowEnergy (K a) (fromCols J L) ∂μ) = _
  rw [integral_sub (hs.div_const 4) hp.1, integral_div]
  rw [show (∫ a, (e₀ + e₁ + e₂ + e₃) a ∂μ) =
      (∫ a, e₀ a ∂μ) + (∫ a, e₁ a ∂μ) + (∫ a, e₂ a ∂μ) + (∫ a, e₃ a ∂μ) by
    exact ((integral_add ((h₀.1.add h₁.1).add h₂.1) h₃.1).trans (by
      rw [integral_add' (h₀.1.add h₁.1) h₂.1, integral_add' h₀.1 h₁.1]))]
  simp only [e₀, e₁, e₂, e₃, h₀.2, h₁.2, h₂.2, h₃.2, hp.2]

theorem rowGap_mul_const (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (f : ℝ → ℝ) (v : ℝ) : rowGap d J L (fun x => f x * v) = rowGap d J L f * v := by
  have scale {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix (SignedIndex d) ι ℝ) :
      rowEnergy (fun x => f x * v) V = rowEnergy f V * v := by
    have hs : (Vᵀ * V).IsHermitian := by simpa using isHermitian_conjTranspose_mul_self V
    simp only [rowEnergy, hs.trace_cfc, RCLike.ofReal_real_eq_id, id_eq, Finset.sum_mul]
  simp only [rowGap, scale]
  ring

/-- Integrate any lower bounds for the scalar resolvent weights. Subsets of
the singular indices may be retained when a mixture only controls a spectral band. -/
theorem rowGap_ge_integrated_weights (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (μ : Measure ℝ) (w f : ℝ → ℝ) (hp : ∀ᵐ h ∂μ, 0 < h ∧ 0 ≤ w h)
    (hf : ∀ x, 0 ≤ x → Integrable (fun h => logRemainder h x * w h) μ ∧
      ∫ h, logRemainder h x * w h ∂μ = f x)
    (s t : Finset (SignedIndex d)) (b : SignedIndex d → SignedIndex d → ℝ)
    (hb : ∀ i ∈ s, ∀ j ∈ t,
      let k := fun h => w h / ((h + 4*gramValues J i)*(h + 4*gramValues L j))
      Integrable k μ ∧ b i j ≤ ∫ h, k h ∂μ) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (∑ i ∈ s, ∑ j ∈ t, (mixedGram D J L i j)^2 * b i j) / 2 ≤ rowGap d J L f := by
  intro D
  let K i j h := w h / ((h + 4*gramValues J i)*(h + 4*gramValues L j))
  let c i j := (mixedGram D J L i j)^2
  let G h := ∑ i ∈ s, ∑ j ∈ t, c i j * K i j h
  have hk i (hi : i ∈ s) j (hj : j ∈ t) : Integrable (fun h => c i j * K i j h) μ :=
    (hb i hi j hj).1.const_mul _
  have hsum i (hi : i ∈ s) := integrable_finsetSum t (hk i hi)
  have he : (∑ i ∈ s, ∑ j ∈ t, c i j * b i j) ≤ ∫ h, G h ∂μ := by
    unfold G
    rw [integral_finsetSum _ hsum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_finsetSum _ (hk i hi)]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i hi j hj).2 (sq_nonneg _)
  have hg := rowGap_mixture μ d J L (fun h x => logRemainder h x * w h) f hf
  refine (div_le_div_of_nonneg_right he (by norm_num)).trans ?_
  rw [← hg.2, ← integral_div]
  apply integral_mono_ae ((integrable_finsetSum _ hsum).div_const 2) hg.1
  filter_upwards [hp] with h hh
  rw [rowGap_mul_const]
  have hpart : G h ≤ ∑ i, ∑ j, c i j * K i j h := by
    have nn i j : 0 ≤ c i j * K i j h := by
      have h₁ := gramValues_nonneg J i
      have h₂ := gramValues_nonneg L j
      have h₃ := hh.1
      exact mul_nonneg (sq_nonneg _) (div_nonneg hh.2 (mul_nonneg (by positivity) (by positivity)))
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_univ_sum_of_nonneg (nn i)).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg (fun i => Finset.sum_nonneg fun j _ => nn i j)
  apply (div_le_div_of_nonneg_right hpart (by norm_num)).trans
  have bound := mul_le_mul_of_nonneg_right (logRemainder_gap_mixed d J L h hh.1) hh.2
  convert! bound using 1
  simp only [c, K, Finset.sum_div, Finset.sum_mul]
  congr 1 with i
  congr 1 with j
  ring

/-- The entropy curvature estimate over all pairs of singular directions. -/
theorem entropyEnergy_gap (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (∑ i, ∑ j, (mixedGram D J L i j)^2 * (4 * (δ + gramValues J i + gramValues L j))⁻¹) / 2
      ≤ rowGap d J L (entropyEnergy δ) := by
  refine rowGap_ge_integrated_weights d J L (volume.restrict (Ioi δ)) (fun _ => 1)
    (entropyEnergy δ) ?_ ?_ Finset.univ Finset.univ _ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact ⟨hδ.trans hh, zero_le_one⟩
  · intro x hx
    simp only [mul_one]
    exact ⟨(integral_logRemainder δ x hδ hx).1, (integral_logRemainder δ x hδ hx).2⟩
  · intro i _ j _
    have ha := gramValues_nonneg J i
    have hb := gramValues_nonneg L j
    simp only [one_div]
    exact ⟨integrableOn_Ioi_mul_resolvent hδ (by positivity) (by positivity),
      by simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb] using
        entropy_curvature_weight (s := √(gramValues J i)) (t := √(gramValues L j)) hδ⟩

/-- Singular directions with singular value in the interval (0, 1]. -/
@[expose] noncomputable def smallIndices {d : ℕ} (J : Matrix (SignedIndex d) (SignedIndex d) ℝ) :=
  Finset.univ.filter fun i => 0 < gramValues J i ∧ gramValues J i ≤ 1

/-- The small-energy estimate retains pairs of positive singular values at most one. -/
theorem smallEnergy_gap (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (∑ i ∈ smallIndices J, ∑ j ∈ smallIndices L, (mixedGram D J L i j)^2 *
      (100 * (√(gramValues J i) + √(gramValues L j)))⁻¹) / 2 ≤ rowGap d J L smallEnergy := by
  apply rowGap_ge_integrated_weights d J L (volume.restrict (Ioc 0 1)) Real.sqrt smallEnergy
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    exact ⟨hh.1, Real.sqrt_nonneg h⟩
  · intro x hx
    exact ⟨(intervalIntegrable_smallEnergy hx).1, (intervalIntegral.integral_of_le zero_le_one).symm⟩
  · intro i hi j hj
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      apply ContinuousOn.intervalIntegrable
      apply Real.continuous_sqrt.continuousOn.div (by fun_prop)
      intro x hx
      have hx' : 0 ≤ x := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx).1
      exact mul_ne_zero (by linarith [ha.1]) (by linarith [hb.1])
    · simpa only [intervalIntegral.integral_of_le zero_le_one, Real.sq_sqrt ha.1.le,
        Real.sq_sqrt hb.1.le] using small_curvature_weight (Real.sqrt_pos.2 ha.1)
          (Real.sqrt_pos.2 hb.1) (Real.sqrt_le_one.mpr ha.2) (Real.sqrt_le_one.mpr hb.2)

end TimeFrequency.DyadicTriangularHilbert

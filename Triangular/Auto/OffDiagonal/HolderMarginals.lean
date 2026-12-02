module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X Y 𝕂 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕂]
  {μ : Measure X} {ν : Measure Y}

/-- Pullback along a map whose pushforward is dominated by the target measure
is contractive on every measurable `Lᵖ` input. -/
theorem eLpNorm_comp_le_of_map_le {π : X → Y} (hm : Measurable π) (hb : μ.map π ≤ ν)
    {F : Y → 𝕂} {p : ℝ≥0∞} (hF : MemLp F p ν) :
    eLpNorm (F ∘ π) p μ ≤ eLpNorm F p ν := by
  rw [← eLpNorm_map_measure (hF.aestronglyMeasurable.mono_measure hb) hm.aemeasurable]
  exact eLpNorm_mono_measure F hb

/-- Hölder's inequality on a common measure space, with each input norm
measured on a space dominating its marginal. -/
theorem lintegral_triple_le_of_marginals {π₀ π₁ π₂ : X → Y}
    (h₀ : Measurable π₀) (h₁ : Measurable π₁) (h₂ : Measurable π₂)
    (m₀ : μ.map π₀ ≤ ν) (m₁ : μ.map π₁ ≤ ν) (m₂ : μ.map π₂ ≤ ν)
    {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H : Y → 𝕂} (hf : MemLp F p ν) (hg : MemLp G q ν) (hh : MemLp H r ν) :
    ∫⁻ x, ‖F (π₀ x) * G (π₁ x) * H (π₂ x)‖ₑ ∂μ ≤
      eLpNorm F p ν * eLpNorm G q ν * eLpNorm H r ν := by
  let t := (p⁻¹+q⁻¹)⁻¹
  have : ENNReal.HolderTriple p q t := ENNReal.HolderTriple.of p q
  have : ENNReal.HolderTriple t r 1 := ⟨by simpa [t] using hs⟩
  have b₀ := eLpNorm_comp_le_of_map_le h₀ m₀ hf
  have b₁ := eLpNorm_comp_le_of_map_le h₁ m₁ hg
  have b₂ := eLpNorm_comp_le_of_map_le h₂ m₂ hh
  have f : MemLp (F ∘ π₀) p μ := b₀.trans_lt hf
  have g : MemLp (G ∘ π₁) q μ := b₁.trans_lt hg
  have h : MemLp (H ∘ π₂) r μ := b₂.trans_lt hh
  let fg := (F ∘ π₀) * (G ∘ π₁)
  have fg_mem : MemLp fg t μ := f.mul g
  have all_mem : MemLp (fg * (H ∘ π₂)) 1 μ := fg_mem.mul h
  change ∫⁻ x, ‖(fg * (H ∘ π₂)) x‖ₑ ∂μ ≤ _
  rw [← eLpNorm_one_eq_lintegral_eNorm all_mem.aestronglyMeasurable]
  have fg_le : eLpNorm fg t μ ≤ eLpNorm (F ∘ π₀) p μ * eLpNorm (G ∘ π₁) q μ :=
    eLpNorm_smul_le_mul_eLpNorm f.aestronglyMeasurable g.aestronglyMeasurable
  exact (eLpNorm_smul_le_mul_eLpNorm fg_mem.aestronglyMeasurable h.aestronglyMeasurable).trans
    (mul_le_mul' (fg_le.trans (mul_le_mul' b₀ b₁)) b₂)

end MeasureTheory

module

public import Triangular.Auto.OffDiagonal.Haar
public import Triangular.Auto.OffDiagonal.WeightedSum

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The full Hölder-range assertion of the article. The finite constant is chosen
before the scalar field, scale set and three inputs. -/
@[expose] def FiniteFullHolderEstimate : Prop :=
  ∀ p₀ p₁ p₂ : ℝ, 1 < p₀ → 1 < p₁ → 1 < p₂ → p₀⁻¹ + p₁⁻¹ + p₂⁻¹ = 1 →
    ∃ C : ℝ≥0, ∀ (𝕂 : Type) [RCLike 𝕂] (S : Finset ℤ) (F₀ F₁ F₂ : ℝ × ℝ → 𝕂),
      MemLp F₀ (.ofReal p₀) μ2 → MemLp F₁ (.ofReal p₁) μ2 →
      MemLp F₂ (.ofReal p₂) μ2 →
      absoluteForm S F₀ F₁ F₂ ≤ (C : ℝ≥0∞) * eLpNorm F₀ (.ofReal p₀) μ2 *
        eLpNorm F₁ (.ofReal p₁) μ2 * eLpNorm F₂ (.ofReal p₂) μ2

/-- Domination of the signed form, including arbitrary tile-dependent coefficients. -/
theorem signedForm_le_absoluteForm {𝕂 : Type*} [RCLike 𝕂] (S : Finset ℤ)
    (c : ℤ → Tile → 𝕂) (hc : ∀ k ∈ S, ∀ q, ‖c k q‖ₑ ≤ 1)
    (F₀ F₁ F₂ : ℝ × ℝ → 𝕂) :
    ‖∑ k ∈ S, ∑' q, c k q * localForm k q F₀ F₁ F₂‖ₑ ≤ absoluteForm S F₀ F₁ F₂ :=
  eNorm_sum_tsum_mul_le S c _ hc

end TimeFrequency.DyadicTriangularHilbert

module

public import Triangular.Auto.OffDiagonal.MixedMaskLoss
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_atom_bound (U : Finset (ι × ι)) (h : ℝ) :
    (∑ i, ∑ j, if (i,j) ∈ U then h else 0) = U.card*h := by
  rw [← Fintype.sum_prod_type']
  simp

/-- Normalizations of the absolute and squared discarded masses on a finite
probability grid. Each retained atom in either coordinate has weight w. -/
theorem discarded_entry_sums (F : Matrix ι ι ℝ) (U : Finset (ι × ι)) {a w : ℝ}
    (hw : 0 ≤ w) (hf : ∀ i j, |F i j| ≤ if (i,j) ∈ U then w*a else 0) :
    let ρ := (U.card : ℝ)*w^2
    w*F.entryAbsSum ≤ a*ρ ∧ (Fᵀ*F).trace ≤ a^2*ρ := by
  intro ρ
  have h₁ : F.entryAbsSum ≤ U.card*(w*a) := by
    rw [← sum_atom_bound]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hf i j
  have h₂ : (Fᵀ*F).trace ≤ U.card*(w*a)^2 := by
    rw [← sum_atom_bound,trace_mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,← sq]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf i j) 2
    by_cases p : (i,j) ∈ U <;> simpa only [p,ite_true,ite_false,sq_abs,zero_pow (by decide : 2 ≠ 0)] using h
  exact ⟨(mul_le_mul_of_nonneg_left h₁ hw).trans_eq (by dsimp [ρ]; ring),
    h₂.trans_eq (by dsimp [ρ]; ring)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Entry bound for the other edge's range Gram in the normalized atom basis. -/
theorem abs_rangeGram_entry_le {κ : Type*} [Fintype κ] (L : Matrix ι κ ℝ) {w lam : ℝ}
    (hw : (Fintype.card κ : ℝ)*w = 1) (hlam : 0 ≤ lam)
    (hL : ∀ i j, |L i j| ≤ w * √lam) (i j : ι) : |(L*Lᵀ) i j| ≤ w*lam := by
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : κ, (w*√lam)*(w*√lam) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hL i k) (hL j k) (abs_nonneg _) ((abs_nonneg _).trans (hL i k))
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      linear_combination (w*lam)*hw + ((Fintype.card κ : ℝ)*w^2)*(Real.sq_sqrt hlam)

/-- At the normalization of the two density layers, the entire mixed energy
lost on a child is at most the discarded support density. This applies in
either orientation by exchanging the thresholds and transposing the edge. -/
theorem mixedEnergy_loss_le_discarded_density (s t : Finset ι) (J : Matrix ι ι ℝ)
    {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian) (U : Finset (ι × ι))
    {lam μ w : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hw : 0 ≤ w)
    (hY' : ∀ i j, |Y i j| ≤ w*μ) :
    let δ := lam*μ
    let a := (8*√δ)⁻¹
    let K := maskProjection s * J * maskProjection t
    (∀ i, ∑ j, |J i j| ≤ 2*a*μ) → (∀ j, ∑ i, |J i j| ≤ 2*a*lam) →
    (∀ i j, |(J-K) i j| ≤ if (i,j) ∈ U then w*a else 0) →
    mixedEnergy δ (J*Jᵀ) Y - mixedEnergy δ (K*Kᵀ) Y ≤ (U.card : ℝ)*w^2 := by
  intro δ a K row col diff
  let ρ := (U.card : ℝ)*w^2
  have hδ : 0 < δ := mul_pos hlam hμ
  have ha : 0 < a := by dsimp [a]; positivity
  have scale : 64*a^2*δ = 1 := by
    dsimp [a]
    rw [_root_.mul_inv_rev, mul_pow, inv_pow, Real.sq_sqrt hδ.le]
    field_simp
    ring
  have prod : (2*a*μ)*(2*a*lam) = 1/16 := by dsimp [δ] at scale; linarith
  have h := mixedEnergy_mask_loss s t J hY hδ.le (r := 2*a*μ) (c := 2*a*lam)
    (by positivity) (by positivity) (mul_nonneg hw hμ.le) prod.le hY' row col
  change _ ≤ 2*(w*μ)*(2*a*lam)*(J-K).entryAbsSum/(1-((2*a*μ)*(2*a*lam))) +
    2*δ*((J-K)ᵀ*(J-K)).trace at h
  rw [prod] at h
  obtain ⟨h₁,h₂⟩ := discarded_entry_sums (J-K) U hw diff
  change w*(J-K).entryAbsSum ≤ a*ρ at h₁
  change ((J-K)ᵀ*(J-K)).trace ≤ a^2*ρ at h₂
  apply h.trans
  calc
    _ = (64/15:ℝ)*δ*a*(w*(J-K).entryAbsSum) + 2*δ*((J-K)ᵀ*(J-K)).trace := by dsimp [δ]; ring
    _ ≤ (64/15:ℝ)*δ*a*(a*ρ) + 2*δ*(a^2*ρ) := by gcongr
    _ = (47/480:ℝ)*ρ := by linear_combination (47/480:ℝ)*ρ*scale
    _ ≤ ρ := by have hn : 0 ≤ ρ := by dsimp [ρ]; positivity
                linarith

end
end TimeFrequency.DyadicTriangularHilbert

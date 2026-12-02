module

public import Triangular.Auto.OffDiagonal.SmallBandEnergy
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace TimeFrequency.DyadicTriangularHilbert
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def cutoff (δ x : ℝ) : ℝ := if x ≤ δ then 1 else 0

private def domainCut (δ : ℝ) (J : Matrix ι ι ℝ) := gramBasis J *
  diagonal (cutoff δ ∘ gramValues J) * (gramBasis J)ᵀ

private theorem smallTrace_cut (δ : ℝ) (D J L T : Matrix ι ι ℝ) :
    smallTrace δ D J L T =
      (D * (L * domainCut δ L) * T * (J * domainCut δ J)ᵀ).trace := by
  let P := gramBasis J
  let Q := gramBasis L
  let p := cutoff δ ∘ gramValues J
  let q := cutoff δ ∘ gramValues L
  let M := mixedGram D J L
  let N := middleInGramBases J L T
  have he : smallTrace δ D J L T = (diagonal p * M * diagonal q * N).trace := by
    rw [smallTrace,sum_filter,Fintype.sum_prod_type]
    simp only [Matrix.trace,Matrix.diag_apply]
    apply sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    apply sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,M,N,p,q,Function.comp_apply,cutoff,max_le_iff]
    split_ifs <;> simp_all
  rw [he]
  let F := diagonal p * Pᵀ * Jᵀ
  let G := D * L * Q * diagonal q * Qᵀ * T * P
  calc
    _ = (F*G).trace := by simp only [F,G,M,N,mixedGram,middleInGramBases,P,Q,Matrix.mul_assoc]
    _ = (G*F).trace := trace_mul_comm ..
    _ = _ := by
      simp only [F,G,p,q,P,Q,domainCut,Matrix.transpose_mul,Matrix.transpose_transpose,
        Matrix.diagonal_transpose,Matrix.mul_assoc]

private theorem value_cut_eq (u x : ℝ) (hu : 0 < u) (hx : 0 ≤ x) :
    x * cutoff (u^2) (x^2) = u * smallValue (u⁻¹ * x) := by
  have hs : x^2 ≤ u^2 ↔ x ≤ u := by constructor <;> intro h <;> nlinarith
  have ht : u⁻¹*x ≤ 1 ↔ x ≤ u := by rw [← div_eq_inv_mul,div_le_iff₀ hu,one_mul]
  by_cases h : x ≤ u <;> simp [cutoff,smallValue,hs,ht,h,hu.ne']

private theorem edge_domainCut {A : Matrix ι ι ℝ} (S : RealSingularFrame A) {u : ℝ} (hu : 0 < u) :
    A * domainCut (u^2) A = u • smallBandMatrix (S.scale u⁻¹ (inv_nonneg.mpr hu.le)) := by
  have changeBasis := (gramSpectralBasis A).reweight_eq S.domainBasis (cutoff (u^2))
  change domainCut (u^2) A = S.right * diagonal (fun i => cutoff (u^2) (S.value i^2)) * S.rightᵀ at changeBasis
  rw [changeBasis]
  change A * _ = u • (S.left * diagonal (fun i => smallValue (u⁻¹ * S.value i)) * S.rightᵀ)
  conv_lhs => lhs; rw [S.factor]
  have cancel : S.rightᵀ * S.right = 1 := mul_eq_one_comm.mp S.right_orthogonal
  calc
    _ = S.left * (diagonal S.value * (S.rightᵀ*S.right) * diagonal (fun i => cutoff (u^2) (S.value i^2))) * S.rightᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [cancel,Matrix.mul_one,Matrix.diagonal_mul_diagonal,← Matrix.smul_mul,← Matrix.mul_smul,
        ← Matrix.diagonal_smul]
      simp only [value_cut_eq _ _ hu (S.nonneg _)]
      rfl

/-- On a square the actual low band of the trace split is controlled by the
full row-star gaps of the rescaled matrices. -/
theorem signedTriangle_small_le (d : ℕ) (A B C : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {u : ℝ} (hu : 0 < u) (hA : ‖A‖ ≤ 1) :
    let D := signMatrix d
    let B' := u⁻¹ • B
    let C' := u⁻¹ • C
    |smallTrace (u^2) D Bᵀ C (D*A*D)| ≤ 400 * u^2 *
      (rowGap d Aᵀ B' smallEnergy + rowGap d B'ᵀ C' smallEnergy + rowGap d C'ᵀ A smallEnergy) := by
  intro D B' C'
  obtain ⟨S⟩ := RealSingularFrame.exists_frame A
  obtain ⟨U⟩ := RealSingularFrame.exists_frame B
  obtain ⟨V⟩ := RealSingularFrame.exists_frame C
  let U' := U.scale u⁻¹ (inv_nonneg.mpr hu.le)
  let V' := V.scale u⁻¹ (inv_nonneg.mpr hu.le)
  have hS : smallBandMatrix S = A := by
    calc
      _ = S.left * diagonal S.value * S.rightᵀ := by
        simp only [smallBandMatrix,Function.comp_def,smallValue,ite_eq_left ((S.value_le_opNorm _).trans hA)]
      _ = _ := S.factor.symm
  have hB := congrArg Matrix.transpose (edge_domainCut U.transpose hu)
  change (Bᵀ*domainCut (u^2) Bᵀ)ᵀ = _ at hB
  have transcut : (smallBandMatrix (U.transpose.scale u⁻¹ (inv_nonneg.mpr hu.le)))ᵀ = smallBandMatrix U' := by
    simp only [smallBandMatrix,RealSingularFrame.scale,RealSingularFrame.transpose,U',
      Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,Matrix.mul_assoc]
  rw [Matrix.transpose_smul,transcut] at hB
  rw [smallTrace_cut,hB,edge_domainCut V hu]
  change |(D * (u • smallBandMatrix V') * (D*A*D) * (u • smallBandMatrix U')).trace| ≤ _
  conv_lhs => rw [← hS]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,abs_mul,abs_of_pos hu]
  have h := smallBand_trace_le_gaps d S U' V'
  change |(D * smallBandMatrix V' * D * smallBandMatrix S * D * smallBandMatrix U').trace| ≤ _ at h
  have step := mul_le_mul_of_nonneg_left h (sq_nonneg u)
  simp only [Matrix.mul_assoc] at step ⊢
  convert! step using 1 <;> ring

/-- The weighted triangular trace over any finite family of squares. Each
term on the right is an energy sum on the original, untruncated matrices. -/
theorem sum_signedTriangle_le {α : Type*} (s : Finset α) (d : α → ℕ)
    (A B C : ∀ q, Matrix (SignedIndex (d q)) (SignedIndex (d q)) ℝ)
    (w : α → ℝ) (hw : ∀ q ∈ s, 0 ≤ w q) {u : ℝ} (hu : 0 < u)
    (hA : ∀ q ∈ s, ‖A q‖ ≤ 1) :
    let D := fun q => signMatrix (d q)
    let X := fun q => A q * D q * B q
    let Y := fun q => (A q)ᵀ * D q * (C q)ᵀ
    let B' := fun q => u⁻¹ • B q
    let C' := fun q => u⁻¹ • C q
    ∑ q ∈ s, w q * |(D q*C q*D q*A q*D q*B q).trace| ≤
      √(16 * (∑ q ∈ s, w q * rowGap (d q) (B q)ᵀ (C q) (entropyEnergy (u^2))) *
        ∑ q ∈ s, w q * (((X q)ᵀ*X q).trace + ((Y q)ᵀ*Y q).trace)) +
      400*u^2 * ∑ q ∈ s, w q * (rowGap (d q) (A q)ᵀ (B' q) smallEnergy +
        rowGap (d q) (B' q)ᵀ (C' q) smallEnergy + rowGap (d q) (C' q)ᵀ (A q) smallEnergy) := by
  intro D X Y B' C'
  let hi q := largeTrace (u^2) (D q) (B q)ᵀ (C q) (D q*A q*D q)
  let lo q := smallTrace (u^2) (D q) (B q)ᵀ (C q) (D q*A q*D q)
  calc
    _ ≤ ∑ q ∈ s, (w q * |hi q| + w q * |lo q|) := by
      apply sum_le_sum
      intro q hq
      rw [signedTriangle_trace_split (d q) (A q) (B q) (C q) (u^2),← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le ..) (hw q hq)
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add
      · exact Real.le_sqrt_of_sq_le (sum_largeTrace_sq_le s d A B C w hw (sq_pos_of_pos hu))
      · rw [mul_sum]
        apply sum_le_sum
        intro q hq
        have h := mul_le_mul_of_nonneg_left (signedTriangle_small_le (d q) (A q) (B q) (C q) hu (hA q hq)) (hw q hq)
        exact h.trans_eq (by dsimp only [B',C']; ring)

end
end TimeFrequency.DyadicTriangularHilbert

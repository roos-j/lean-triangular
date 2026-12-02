module

public import Triangular.Auto.OffDiagonal.MaskLoss
public import Triangular.Auto.OffDiagonal.MixedDomain
public import Triangular.Auto.OffDiagonal.TraceLogPerturbation
public import Triangular.Auto.OffDiagonal.GramOrder
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace TimeFrequency.DyadicTriangularHilbert
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def logBarrier (x : ℝ) := -Real.log (1-x)

private theorem logBarrier_increment {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1/2) :
    0 ≤ logBarrier y-logBarrier x ∧ logBarrier y-logBarrier x ≤ 2*(y-x) := by
  have hx : 0 < 1-x := by linarith
  have hp : 0 < 1-y := by linarith
  have hi : logBarrier y - logBarrier x = Real.log ((1-x)/(1-y)) := by
    rw [Real.log_div hx.ne' hp.ne']; unfold logBarrier; ring
  rw [hi]
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr (by linarith)), ?_⟩
  apply (Real.log_le_sub_one_of_pos (div_pos hx hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-2*y by linarith)]

private theorem cfc_logBarrier {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    cfc logBarrier X = -cfc Real.log (1-X) := by
  have affine : cfc (fun x : ℝ => 1-x) X = 1-X := by simpa using hX.cfc_one_sub_mul 1
  rw [← affine, ← cfc_comp' Real.log (fun x : ℝ => 1-x) X
    ((X.finite_real_spectrum.image _).continuousOn _) (X.finite_real_spectrum.continuousOn _)
    hX.isSelfAdjoint, ← cfc_neg]
  rfl

private theorem trace_logBarrier_domain (J : Matrix ι ι ℝ) :
    (cfc logBarrier (Jᵀ*J)).trace = -(cfc Real.log (1-J*Jᵀ)).trace := by
  have eq := trace_cfc_conjTranspose_mul_eq J logBarrier (by simp [logBarrier])
  have herm : (J*Jᵀ).IsHermitian := by simpa using isHermitian_mul_conjTranspose_self J
  simpa only [conjTranspose_eq_transpose_of_trivial,cfc_logBarrier herm,trace_neg] using eq

/-- The terminal mixed energy is controlled by the traces of the two Grams,
uniformly in the dimension of the atom space. -/
theorem mixedEnergy_terminal_bound {δ : ℝ} (hδ : 0 < δ) {X Y : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hx : X ≤ (1/16 : ℝ) • 1) (hy : Y ≤ 1) :
    mixedEnergy δ X Y ≤ (Real.log (1+1/δ)+1/8)*Y.trace + 2*δ*X.trace := by
  have small i := hX.eigenvalues_le_of_le_smul_one hx i
  have unit i := hY.eigenvalues_le_of_le_smul_one (M := 1) (by simpa using hy) i
  have point i : logBarrier (hX.1.eigenvalues i) ≤ 2*hX.1.eigenvalues i := by
    have h := (logBarrier_increment (hX.eigenvalues_nonneg i) (by linarith [small i])).2
    simpa [logBarrier] using h
  have entropy : (cfc (entropyEnergy δ) Y).trace ≤ Real.log (1+1/δ)*Y.trace := by
    rw [hY.1.trace_cfc,hY.1.trace_eq_sum_eigenvalues,Finset.mul_sum]
    refine sum_le_sum fun i _ => (entropyEnergy_bounds hδ (hY.eigenvalues_nonneg i)).2.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (hY.eigenvalues_nonneg i)
    apply Real.log_le_log (by have := hY.eigenvalues_nonneg i; positivity)
    gcongr
    exact unit i
  have pure : (cfc logBarrier X).trace ≤ 2*X.trace := by
    rw [hX.1.trace_cfc,hX.1.trace_eq_sum_eigenvalues,Finset.mul_sum]
    exact sum_le_sum fun i _ => point i
  have mixed : (Y * cfc logBarrier X).trace ≤ (1/8)*Y.trace := by
    calc
      _ ≤ (Y * cfc (fun _ : ℝ => (1/8 : ℝ)) X).trace := by
        rw [hX.1.trace_mul_cfc_eq_sum hY.1,hX.1.trace_mul_cfc_eq_sum hY.1]
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        apply mul_le_mul_of_nonneg_left (by linarith [point j,small j])
        exact mul_nonneg (hY.eigenvalues_nonneg i) (sq_nonneg _)
      _ = _ := by rw [cfc_const _ X hX.1.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul]
  rw [cfc_logBarrier hX.1,Matrix.mul_neg,trace_neg] at mixed
  rw [cfc_logBarrier hX.1,trace_neg] at pure
  simp only [mixedEnergy,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,smul_eq_mul]
  linarith only [entropy,mixed,mul_le_mul_of_nonneg_left pure hδ.le]

/-- The pure logarithmic term in the mixed energy loses at most twice the
squared Hilbert–Schmidt mass discarded by the two coordinate projections. -/
theorem logBarrier_mask_loss (s t : Finset ι) (J : Matrix ι ι ℝ) (hJ : ‖J‖ ≤ 1/4) :
    let K := maskProjection s * J * maskProjection t
    (cfc Real.log (1-K*Kᵀ)).trace - (cfc Real.log (1-J*Jᵀ)).trace ≤
      2 * ((J-K)ᵀ*(J-K)).trace := by
  intro K
  have hn : ‖J‖^2 ≤ (1/16:ℝ) := by nlinarith [sq_nonneg ‖J‖, mul_self_le_mul_self (norm_nonneg _) hJ]
  have alg : ‖J‖^2 • (1 : Matrix ι ι ℝ) ≤ (1/16 : ℝ) • 1 := by
    exact smul_le_smul_of_nonneg_right hn zero_le_one
  have hd := J.transpose_mul_le_opNorm_sq.trans alg
  have hr := J.mul_transpose_le_opNorm_sq.trans alg
  have h := (trace_cfc_gram_compression J (maskProjection s) (maskProjection t)
    (maskProjection_hermitian s) (maskProjection_sq s) (maskProjection_hermitian t)
    (maskProjection_sq t) (by norm_num) hd hr logBarrier (by simp [logBarrier])
    (fun x y _ hxy hy => logBarrier_increment hxy (by linarith))).2
  change (cfc logBarrier (Jᵀ*J)).trace - (cfc logBarrier (Kᵀ*K)).trace ≤ _ at h
  rwa [trace_logBarrier_domain J,trace_logBarrier_domain K,neg_sub_neg] at h

/-- Mixed-energy loss under a child mask with the paper's Schur product.
The entry bound on the other Gram is in the probability-normalized atom basis. -/
theorem mixedEnergy_mask_loss (s t : Finset ι) (J : Matrix ι ι ℝ) {Y : Matrix ι ι ℝ}
    (hY : Y.IsHermitian) {δ r c y : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hy : 0 ≤ y) (hrc : r*c ≤ 1/16) (hY' : ∀ i j, |Y i j| ≤ y)
    (hrow : ∀ i, ∑ j, |J i j| ≤ r) (hcol : ∀ j, ∑ i, |J i j| ≤ c) :
    let K := maskProjection s * J * maskProjection t
    mixedEnergy δ (J*Jᵀ) Y - mixedEnergy δ (K*Kᵀ) Y ≤
      2*y*c*(J-K).entryAbsSum/(1-r*c) + 2*δ*((J-K)ᵀ*(J-K)).trace := by
  intro K
  have entry (i j) : |K i j| ≤ |J i j| := by
    dsimp only [K]; rw [maskProjection_apply]; split <;> simp
  have hop := J.l2_opNorm_le_sqrt_row_mul_col hr hc hrow hcol
  have pure := logBarrier_mask_loss s t J (hop.trans (by
    apply (Real.sqrt_le_iff).mpr; exact ⟨by norm_num,by linarith⟩))
  have mixed := abs_trace_log_gram_sub_le J K hY hr hc hy (by linarith) hY' hrow
    (fun i => (sum_le_sum fun j _ => entry i j).trans (hrow i)) hcol
    (fun j => (sum_le_sum fun i _ => entry i j).trans (hcol j))
  have hh := (neg_le_abs _).trans mixed
  have hs := mul_le_mul_of_nonneg_left pure hδ
  change δ * ((cfc Real.log (1-K*Kᵀ)).trace - (cfc Real.log (1-J*Jᵀ)).trace) ≤ _ at hs
  simp only [mixedEnergy,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,smul_eq_mul]
  linarith only [hh,hs]

end
end TimeFrequency.DyadicTriangularHilbert

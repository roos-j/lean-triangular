module

public import Triangular.Auto.OffDiagonal.MatrixAbsoluteSums
public import Triangular.Auto.OffDiagonal.MatrixSchur
public import Triangular.Auto.OffDiagonal.LogResolvent
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The Taylor series of the negative logarithm under a finite spectral trace.
The Hermitian multiplier may fail to commute with the argument. -/
theorem hasSum_trace_pow_div_neg_log {X Y : Matrix ι ι ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hx : ‖X‖ < 1) :
    HasSum (fun n : ℕ => (Y * X^(n+1)).trace / (n+1 : ℝ)) (-(Y * cfc Real.log (1-X)).trace) := by
  let w (i j : ι) := hY.eigenvalues i * ‖inner ℝ (hY.eigenvectorBasis i) (hX.eigenvectorBasis j)‖^2
  have hs (i j : ι) :
      HasSum (fun n : ℕ => w i j * ((hX.eigenvalues j)^(n+1)/(n+1 : ℝ)))
        (w i j * (-Real.log (1-hX.eigenvalues j))) := by
    let : Nonempty ι := ⟨j⟩
    have hb : |hX.eigenvalues j| < 1 := (spectrum.norm_le_norm_of_mem (hX.eigenvalues_mem_spectrum_real j)).trans_lt hx
    exact (Real.hasSum_pow_div_log_of_abs_lt_one hb).mul_left _
  have affine : cfc (fun x : ℝ => 1-x) X = 1-X := by
    simpa using hX.cfc_one_sub_mul 1
  have logeq : cfc Real.log (1-X) = cfc (fun x : ℝ => Real.log (1-x)) X := by
    rw [← affine, ← cfc_comp' Real.log (fun x : ℝ => 1-x) X
      ((X.finite_real_spectrum.image _).continuousOn _) (X.finite_real_spectrum.continuousOn _) hX.isSelfAdjoint]
  rw [logeq,hX.trace_mul_cfc_eq_sum hY]
  simp_rw [show ∀ n : ℕ, (Y * X^(n+1)).trace =
      ∑ i, ∑ j, w i j * hX.eigenvalues j^(n+1) by
    intro n
    rw [← cfc_pow_id (R := ℝ) X (n+1) hX.isSelfAdjoint,hX.trace_mul_cfc_eq_sum hY]]
  simpa only [sum_div,mul_div_assoc,← sum_neg_distrib,mul_neg,w] using
    hasSum_sum (s := (univ : Finset ι)) (fun i _ =>
      hasSum_sum (s := (univ : Finset ι)) (fun j _ => hs i j))

private theorem norm_le_of_row_absSum {X : Matrix ι ι ℝ} (hX : X.IsHermitian)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ i, ∑ j, |X i j| ≤ k) : ‖X‖ ≤ k := by
  have sym (i j) : X i j = X j i := congrArg (fun A : Matrix ι ι ℝ => A j i) hX.eq
  have hcol (j) : ∑ i, |X i j| ≤ k := by simpa only [fun i => sym i j] using h j
  simpa [← sq, Real.sqrt_sq hk] using X.l2_opNorm_le_sqrt_row_mul_col hk hk h hcol

/-- The weighted logarithmic trace is Lipschitz in the sum of the absolute
entry changes, uniformly in dimension when the absolute row sums are below one. -/
theorem abs_trace_log_sub_le {X Z Y : Matrix ι ι ℝ} (hX : X.IsHermitian)
    (hZ : Z.IsHermitian) (hY : Y.IsHermitian) {k y : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hy : 0 ≤ y) (hx : ∀ i, ∑ j, |X i j| ≤ k) (hz : ∀ i, ∑ j, |Z i j| ≤ k)
    (hy' : ∀ i j, |Y i j| ≤ y) :
    |(Y*cfc Real.log (1-X)).trace - (Y*cfc Real.log (1-Z)).trace| ≤
      y * (X-Z).entryAbsSum * (1-k)⁻¹ := by
  have col (j) : ∑ i, |X i j| ≤ k := by
    have sym (i) : X j i = X i j := congrArg (fun A : Matrix ι ι ℝ => A i j) hX.eq
    simpa only [sym] using hx j
  have H := (hasSum_trace_pow_div_neg_log hX hY ((norm_le_of_row_absSum hX hk hx).trans_lt hk')).sub
    (hasSum_trace_pow_div_neg_log hZ hY ((norm_le_of_row_absSum hZ hk hz).trans_lt hk'))
  let g (n : ℕ) := y*(X-Z).entryAbsSum*k^n
  have major : HasSum g (y*(X-Z).entryAbsSum*(1-k)⁻¹) :=
    (hasSum_geometric_of_lt_one hk hk').mul_left _
  have point (n : ℕ) : |(Y*X^(n+1)).trace / (n+1 : ℝ) - (Y*Z^(n+1)).trace / (n+1 : ℝ)| ≤ g n := by
    rw [← sub_div,← trace_sub,← Matrix.mul_sub,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
    apply (div_le_iff₀ (by positivity)).mpr
    have first := abs_trace_mul_le_entryAbsSum Y (X^(n+1)-Z^(n+1)) hy'
    exact first.trans ((mul_le_mul_of_nonneg_left (entryAbsSum_pow_sub_le X Z hk col hz n) hy).trans_eq
      (by dsimp [g]; ring))
  have upper := hasSum_le (fun n => (le_abs_self _).trans (point n)) H major
  have lower := hasSum_le (fun n => (abs_le.mp (point n)).1) major.neg H
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Replacing a rectangular kernel by another with the same absolute row
and column bounds costs its entrywise ℓ¹ difference in the mixed log trace. -/
theorem abs_trace_log_gram_sub_le (J K : Matrix ι κ ℝ) {Y : Matrix ι ι ℝ}
    (hY : Y.IsHermitian) {r c y : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hsmall : r*c < 1) (hY' : ∀ i j, |Y i j| ≤ y)
    (rJ : ∀ i, ∑ j, |J i j| ≤ r) (rK : ∀ i, ∑ j, |K i j| ≤ r)
    (cJ : ∀ j, ∑ i, |J i j| ≤ c) (cK : ∀ j, ∑ i, |K i j| ≤ c) :
    |(Y*cfc Real.log (1-J*Jᵀ)).trace - (Y*cfc Real.log (1-K*Kᵀ)).trace| ≤
      2*y*c*(J-K).entryAbsSum/(1-r*c) := by
  have rows (A : Matrix ι κ ℝ) (h₁ : ∀ i, ∑ j, |A i j| ≤ r) (h₂ : ∀ j, ∑ i, |A i j| ≤ c) (i) :
      ∑ j, |(A*Aᵀ) i j| ≤ r*c :=
    (row_absSum_mul_le A Aᵀ h₂ i).trans (mul_le_mul_of_nonneg_right (h₁ i) hc)
  have herm (A : Matrix ι κ ℝ) : (A*Aᵀ).IsHermitian := by simpa using isHermitian_mul_conjTranspose_self A
  have h := abs_trace_log_sub_le (herm J) (herm K) hY (mul_nonneg hr hc) hsmall hy
    (rows J rJ cJ) (rows K rK cK) hY'
  apply h.trans
  have loss := entryAbsSum_sub_rangeGram_le J K cJ cK
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sub_nonneg.mpr hsmall.le))
  exact (mul_le_mul_of_nonneg_left loss hy).trans_eq (by ring)

end Matrix

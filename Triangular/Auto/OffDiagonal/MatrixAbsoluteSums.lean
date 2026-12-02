module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

open Finset

namespace Matrix
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Sum of the absolute values of all entries of a real matrix. -/
noncomputable def entryAbsSum (A : Matrix ι κ ℝ) := ∑ i, ∑ j, |A i j|

theorem entryAbsSum_nonneg (A : Matrix ι κ ℝ) : 0 ≤ A.entryAbsSum := by
  unfold entryAbsSum
  positivity

theorem entryAbsSum_transpose (A : Matrix ι κ ℝ) : Aᵀ.entryAbsSum = A.entryAbsSum := sum_comm

theorem entryAbsSum_add_le (A B : Matrix ι κ ℝ) : (A+B).entryAbsSum ≤ A.entryAbsSum+B.entryAbsSum := by
  unfold entryAbsSum
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => abs_add_le ..

omit [Fintype ι] in
theorem row_absSum_mul_le (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) {b : ℝ}
    (hB : ∀ j, ∑ k, |B j k| ≤ b) (i : ι) :
    ∑ k, |(A*B) i k| ≤ (∑ j, |A i j|) * b := by
  calc
    _ ≤ ∑ k, ∑ j, |A i j| * |B j k| := sum_le_sum fun k _ => by
      simpa only [Matrix.mul_apply,abs_mul] using abs_sum_le_sum_abs (fun j => A i j * B j k) univ
    _ = ∑ j, |A i j| * (∑ k, |B j k|) := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)

theorem entryAbsSum_mul_le_of_rows (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) {b : ℝ}
    (hB : ∀ j, ∑ k, |B j k| ≤ b) : (A*B).entryAbsSum ≤ A.entryAbsSum*b := by
  unfold entryAbsSum
  rw [sum_mul]
  exact sum_le_sum fun i _ => row_absSum_mul_le A B hB i

theorem entryAbsSum_mul_le_of_cols (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) {a : ℝ}
    (hA : ∀ j, ∑ i, |A i j| ≤ a) : (A*B).entryAbsSum ≤ B.entryAbsSum*a := by
  rw [← entryAbsSum_transpose (A*B),transpose_mul,← entryAbsSum_transpose B]
  exact entryAbsSum_mul_le_of_rows _ _ hA

theorem abs_trace_mul_le_entryAbsSum (Y X : Matrix ι ι ℝ) {y : ℝ}
    (hY : ∀ i j, |Y i j| ≤ y) : |(Y*X).trace| ≤ y*X.entryAbsSum := by
  rw [← entryAbsSum_transpose X]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,entryAbsSum,mul_sum,transpose_apply]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hY i j

/-- The difference of two rectangular Gram matrices in entrywise ℓ¹ is
controlled by their column sums and the amount by which the factors change. -/
theorem entryAbsSum_sub_rangeGram_le (J K : Matrix ι κ ℝ) {c : ℝ}
    (hJ : ∀ j, ∑ i, |J i j| ≤ c) (hK : ∀ j, ∑ i, |K i j| ≤ c) :
    (J*Jᵀ-K*Kᵀ).entryAbsSum ≤ 2*c*(J-K).entryAbsSum := by
  have he : J*Jᵀ-K*Kᵀ = (J-K)*Jᵀ + K*(J-K)ᵀ := by
    rw [Matrix.sub_mul,transpose_sub,Matrix.mul_sub]; abel
  rw [he]
  apply (entryAbsSum_add_le ..).trans
  have h₁ := entryAbsSum_mul_le_of_rows (J-K) Jᵀ hJ
  have h₂ := entryAbsSum_mul_le_of_cols K (J-K)ᵀ hK
  rw [entryAbsSum_transpose] at h₂
  linarith

variable [DecidableEq ι]

theorem row_absSum_pow_le (A : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ i, ∑ j, |A i j| ≤ b) (n : ℕ) (i : ι) : ∑ j, |(A^n) i j| ≤ b^n := by
  induction n with
  | zero => simp [Matrix.one_apply,apply_ite abs]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (row_absSum_mul_le _ _ hA i).trans (mul_le_mul_of_nonneg_right ih hb)

/-- Perturbation of powers with uniform absolute column and row sum bounds. -/
theorem entryAbsSum_pow_sub_le (A B : Matrix ι ι ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hA : ∀ j, ∑ i, |A i j| ≤ k) (hB : ∀ i, ∑ j, |B i j| ≤ k) (n : ℕ) :
    (A^(n+1)-B^(n+1)).entryAbsSum ≤ (n+1 : ℝ) * k^n * (A-B).entryAbsSum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : A^(n+1+1)-B^(n+1+1) = A*(A^(n+1)-B^(n+1)) + (A-B)*B^(n+1) := by
      rw [pow_succ' A (n+1),pow_succ' B (n+1),Matrix.mul_sub,Matrix.sub_mul]; abel
    rw [eq]
    apply (entryAbsSum_add_le ..).trans
    have h₁ := entryAbsSum_mul_le_of_cols A (A^(n+1)-B^(n+1)) hA
    have h₂ := entryAbsSum_mul_le_of_rows (A-B) (B^(n+1)) (row_absSum_pow_le B hk hB _)
    apply (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right ih hk)) h₂).trans_eq
    push_cast
    ring

end Matrix

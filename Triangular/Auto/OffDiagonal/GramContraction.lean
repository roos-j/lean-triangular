module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

public section

open scoped MatrixOrder

namespace Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]

/-- A range Gram bound for a rectangular right factor controls the change in squared
Frobenius norm, with exactly the same constant. -/
theorem trace_gram_mul_le (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) {c : ℝ}
    (hB : B * Bᵀ ≤ c • 1) :
    ((A*B)ᵀ * (A*B)).trace ≤ c * (Aᵀ * A).trace := by
  have h := ((le_iff.mp hB).mul_mul_conjTranspose_same A).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, trace_mul_comm A Aᵀ] at h
  rw [trace_mul_comm (A*B)ᵀ (A*B), Matrix.transpose_mul]
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp h

/-- Squared Frobenius form of the elementary two-term inequality. -/
theorem trace_gram_sub_le (A B : Matrix ι ν ℝ) :
    ((A-B)ᵀ * (A-B)).trace ≤ 2 * ((Aᵀ*A).trace + (Bᵀ*B).trace) := by
  have h := (posSemidef_conjTranspose_mul_self (A+B)).trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub] at *
  linarith

end Matrix

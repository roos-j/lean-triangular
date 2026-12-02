module

public import Triangular.Auto.OffDiagonal.Atoms
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix

namespace TimeFrequency.DyadicTriangularHilbert

/-- Extending a child matrix by zero gives a factor of √2 on each retained atom. -/
noncomputable def halfMultiplier (d : ℕ) (b : Bool) : Matrix (SignedIndex d) (SignedIndex d) ℝ :=
  Matrix.diagonal fun i => if i.1 = b then Real.sqrt 2 else 0

theorem halfMultiplier_transpose (d : ℕ) (b : Bool) :
    (halfMultiplier d b)ᵀ = halfMultiplier d b := Matrix.diagonal_transpose _

theorem halfMultiplier_complement (d : ℕ) (b : Bool) :
    halfMultiplier d b * halfMultiplier d b + halfMultiplier d (!b) * halfMultiplier d (!b) =
      (2 : ℝ) • (1 : Matrix (SignedIndex d) (SignedIndex d) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    rcases i with ⟨a,i⟩
    cases a <;> cases b <;>
      simp [halfMultiplier, Matrix.diagonal_mul_diagonal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · simp [halfMultiplier, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h,
      Matrix.one_apply_ne h]

/-- The two multipliers zero out every off-child entry and double the
probability weight on the child rectangle. -/
theorem child_edge_apply (d : ℕ) (a b : Bool)
    (W : Matrix (SignedIndex d) (SignedIndex d) ℝ) (i j : SignedIndex d) :
    (halfMultiplier d a * W * halfMultiplier d b) i j =
      if i.1 = a ∧ j.1 = b then 2 * W i j else 0 := by
  simp only [halfMultiplier, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.1 = a <;> by_cases hj : j.1 = b <;> simp [hi, hj]
  rw [mul_right_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Child row operator for a fixed central half and the two neighboring halves. -/
noncomputable def childRow (d : ℕ) (a b : Bool)
    (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) :=
  Matrix.fromCols (halfMultiplier d a * J * halfMultiplier d b)
    (halfMultiplier d a * L * halfMultiplier d (xor a b))

/-- Averaging the range Gram of an edge over the two neighboring halves
restores the range Gram with only its central half multiplier. -/
theorem childEdge_gram_sum (d : ℕ) (a b : Bool) (W : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    let C := halfMultiplier d a
    (C * W * halfMultiplier d b) * (C * W * halfMultiplier d b)ᵀ +
      (C * W * halfMultiplier d (!b)) * (C * W * halfMultiplier d (!b))ᵀ =
      (2 : ℝ) • (C * (W * Wᵀ) * C) := by
  intro C
  have key := congrArg (fun H => (C * W) * H * (Wᵀ * C)) (halfMultiplier_complement d b)
  simpa only [Matrix.transpose_mul, halfMultiplier_transpose, show Cᵀ = C from halfMultiplier_transpose ..,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul] using key

/-- Sum over the two children with prescribed central sign. Dividing by two
gives the conditional expectation of the range Gram in the paper. -/
theorem childRow_conditional_gram (d : ℕ) (a : Bool)
    (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    childRow d a false J L * (childRow d a false J L)ᵀ +
      childRow d a true J L * (childRow d a true J L)ᵀ =
    (2 : ℝ) • (halfMultiplier d a * (J * Jᵀ + L * Lᵀ) * halfMultiplier d a) := by
  simp only [childRow, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hJ := childEdge_gram_sum d a false J
  have hL := childEdge_gram_sum d a (xor a false) L
  have hb : (!(xor a false)) = xor a true := by cases a <;> rfl
  rw [hb] at hL
  simp only [Bool.not_false] at hJ

  rw [Matrix.mul_add, Matrix.add_mul, smul_add, ← hJ, ← hL]
  abel

end TimeFrequency.DyadicTriangularHilbert

module

public import Triangular.Auto.OffDiagonal.MatrixFraction
public import Triangular.Auto.OffDiagonal.TraceQuadratic
import Mathlib.Tactic

public section

open scoped MatrixOrder

namespace Matrix

/-- For inverse coefficients bounded below by the identity, the midpoint gap of
the matrix fractional trace controls the squared Frobenius norm of its residual. -/
theorem trace_fractional_midpoint_remainder {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (K H : Matrix m m ℝ) (N V : Matrix m n ℝ)
    (hK : K.PosDef) (hp : (K + H).PosDef) (hm : (K - H).PosDef)
    (hp₁ : K + H ≤ 1) (hm₁ : K - H ≤ 1) :
    let Z := K⁻¹ * N
    let R := V - H * Z
    (Rᵀ * R).trace ≤
      (((N + V)ᵀ * (K + H)⁻¹ * (N + V)).trace + ((N - V)ᵀ * (K - H)⁻¹ * (N - V)).trace) / 2 -
        (Nᵀ * K⁻¹ * N).trace := by
  intro Z R
  have hZ : K * Z = N := K.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  have hplus : N + V - (K + H) * Z = R := by rw [Matrix.add_mul, hZ]; dsimp [R]; abel
  have hminus : N - V - (K - H) * Z = -R := by rw [Matrix.sub_mul, hZ]; dsimp [R]; abel
  have lower (A : Matrix m m ℝ) (B : Matrix m n ℝ) (ha : A.PosDef) (hle : A ≤ 1) :
      (Bᵀ * B).trace ≤ (Bᵀ * A⁻¹ * B).trace := by
    have hi := ha.inv_antitone_real PosDef.one hle
    rw [inv_one] at hi
    have hd := ((le_iff.mp hi).conjTranspose_mul_mul_same B).trace_nonneg
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, trace_sub, sub_nonneg] using hd
  have side (A : Matrix m m ℝ) (B : Matrix m n ℝ) (ha : A.PosDef) (hle : A ≤ 1) :=
    lower A (B - A * Z) ha hle
  have plus := side (K + H) (N + V) hp hp₁
  have minus := side (K - H) (N - V) hm hm₁
  have eq (A : Matrix m m ℝ) (B : Matrix m n ℝ) (ha : A.PosDef) :=
    fractional_sub_affine_eq A B Z ha.isHermitian (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  simp only [conjTranspose_eq_transpose_of_trivial] at eq
  rw [← eq _ _ hp, hplus] at plus
  rw [← eq _ _ hm, hminus] at minus
  simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, trace_sub, trace_add,
    transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub] at plus minus ⊢
  have e₁ : (Zᵀ * K * Z).trace = (Zᵀ * N).trace := by rw [Matrix.mul_assoc, hZ]
  have e₂ : (Nᵀ * Z).trace = (Nᵀ * K⁻¹ * N).trace := by rw [Matrix.mul_assoc]
  linarith

end Matrix

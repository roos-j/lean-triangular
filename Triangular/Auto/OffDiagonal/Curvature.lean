module

public import Triangular.Auto.OffDiagonal.ChildEnergy
public import Triangular.Auto.OffDiagonal.LogDetCurvature
public import Triangular.Auto.OffDiagonal.TraceQuadratic
import Mathlib.Tactic.Module

public section

open Matrix

namespace TimeFrequency.DyadicTriangularHilbert

/-- The two signed Gram matrices at the ends of the segment, and all their
interpolates, remain positive even if the row operator has a kernel. -/
theorem gram_segment_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (d : ℕ)
    (R : Matrix (SignedIndex d) n ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (Rᵀ * R + t • (Rᵀ * D * R)).PosSemidef := by
  intro D
  let v := fun i : SignedIndex d => 1 + t * haarSign i.1
  have hv : (diagonal v).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    rintro ⟨a,i⟩
    cases a <;> simp [v, haarSign] <;> linarith [ht.1, ht.2]
  have diag : diagonal v = 1 + t • D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, v]
    · simp [D, diagonal_apply_ne _ hij, one_apply_ne hij]
  simpa only [diag, conjTranspose_eq_transpose_of_trivial, Matrix.add_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    using hv.conjTranspose_mul_mul_same R

/-- On the row-star segment the log-determinant Hessian is bounded below by a
fixed quadratic trace whenever the inverse dominates a fixed positive matrix. -/
theorem shiftedGram_curvature_lower {n : Type*} [Fintype n] [DecidableEq n] (d : ℕ)
    (R : Matrix (SignedIndex d) n ℝ) {t h : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hh : 0 < h)
    (W : Matrix n n ℝ) (hW : W.PosSemidef) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    let U := Rᵀ * D * R
    let A := h • (1 : Matrix n n ℝ) + Rᵀ * R
    let V := (A + t • U)⁻¹
    (V - W).PosSemidef →
      HasDerivAt (fun z : ℝ => -((A + z • U)⁻¹ * U).trace) (V * U * V * U).trace t ∧
      (W * U * W * U).trace ≤ (V * U * V * U).trace := by
  intro D U A V hVW
  have hu : U.IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_conjTranspose_mul_mul R (show D.IsHermitian by simp [D]))
  have hs : (A + t • U).PosDef := by
    rw [show A + t • U = h • 1 + (Rᵀ * R + t • U) by dsimp [A]; abel]
    exact (Matrix.PosDef.one.smul hh).add_posSemidef (gram_segment_posSemidef d R ht)
  exact ⟨(negLogDet_line_derivatives A U t (isUnit_iff_ne_zero.mpr hs.det_pos.ne')).2,
    trace_mul_sq_mono_of_posSemidef hW hVW hu⟩

open scoped MatrixOrder in
/-- Resolvent comparison with the separate domain Grams of the two edges.
The difference `2Z - RᵀR` is itself a Gram, obtained by negating the second edge. -/
theorem rowGram_resolvent_comparison (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {t h : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hh : 0 < h) :
    let R := fromCols J L
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    let T := Rᵀ * R
    let U := Rᵀ * D * R
    let Z := fromBlocks (Jᵀ * J) 0 0 (Lᵀ * L)
    (h • 1 + (4 : ℝ) • Z)⁻¹ ≤ (h • 1 + T + t • U)⁻¹ := by
  intro R D T U Z
  let R' := fromCols J (-L)
  have diff : (2 : ℝ) • Z - T = R'ᵀ * R' := by
    dsimp only [T, Z, R, R']
    simp only [transpose_fromCols, fromRows_mul_fromCols, transpose_neg, neg_mul, mul_neg, neg_neg]
    ext (i | i) (j | j) <;> simp [two_mul]
  have hdiff : ((2 : ℝ) • Z - T).PosSemidef := by
    rw [diff, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self R'
  have other : (T + (-t) • U).PosSemidef :=
    gram_segment_posSemidef d R ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hle : h • 1 + T + t • U ≤ h • 1 + (4 : ℝ) • Z := by
    apply Matrix.le_iff.mpr
    convert! (hdiff.smul (show (0:ℝ) ≤ 2 by norm_num)).add other using 1
    module
  have hs : (h • 1 + T + t • U).PosDef := by
    rw [add_assoc]
    exact (PosDef.one.smul hh).add_posSemidef (gram_segment_posSemidef d R ht)
  have hb : (h • 1 + (4 : ℝ) • Z).PosDef := by
    have hp := hs.add_posSemidef (Matrix.le_iff.mp hle)
    convert! hp using 1
    abel
  exact hs.inv_antitone_real hb hle

end TimeFrequency.DyadicTriangularHilbert

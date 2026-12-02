module

public import Triangular.Auto.OffDiagonal.ChildGram
public import Triangular.Auto.OffDiagonal.GramTrace
public import Mathlib.Analysis.Convex.Function

public section

open Matrix

namespace TimeFrequency.DyadicTriangularHilbert

/-- The squared child multiplier is the identity plus the signed Haar diagonal. -/
theorem halfMultiplier_sq (d : ℕ) (b : Bool) :
    halfMultiplier d b * halfMultiplier d b = 1 + haarSign b •
      Matrix.diagonal (fun i : SignedIndex d => haarSign i.1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ⟨a,i⟩
    cases a <;> cases b <;> norm_num [halfMultiplier, haarSign, Matrix.diagonal_mul_diagonal,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · simp [halfMultiplier, Matrix.diagonal_apply_ne _ hij,
      Matrix.one_apply_ne hij]

/-- Products of the two centrally restricted edges split into ordinary and signed parts. -/
theorem halfMultiplier_gram_product (d : ℕ) (a : Bool) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    let C := halfMultiplier d a
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (C * J)ᵀ * (C * L) = Jᵀ * L + haarSign a • (Jᵀ * D * L) := by
  intro C D
  rw [Matrix.transpose_mul, show Cᵀ = C from halfMultiplier_transpose ..,
    Matrix.mul_assoc, ← Matrix.mul_assoc C C, halfMultiplier_sq]
  simp [D, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

theorem childRow_conditional_trace (d : ℕ) (a : Bool)
    (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hconv : ConvexOn ℝ {X : Matrix (SignedIndex d) (SignedIndex d) ℝ | X.PosSemidef}
      (fun X => (cfc f X).trace)) :
    let R := Matrix.fromCols J L
    let D := Matrix.diagonal (fun i : SignedIndex d => haarSign i.1)
    let B := childRow d a false J L
    let E := childRow d a true J L
    (cfc f (Rᵀ * R + haarSign a • (Rᵀ * D * R))).trace ≤
      (1/2 : ℝ) * (cfc f (Bᵀ * B)).trace + (1/2 : ℝ) * (cfc f (Eᵀ * E)).trace := by
  intro R D B E
  let C := halfMultiplier d a
  have trGram {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (V : Matrix ι κ ℝ) : (cfc f (Vᵀ * V)).trace = (cfc f (V * Vᵀ)).trace := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using trace_cfc_conjTranspose_mul_eq V f hf
  have psd {ι κ : Type} [Fintype ι] [Fintype κ] (V : Matrix ι κ ℝ) :
      (V * Vᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose V
  have dom : (C * R)ᵀ * (C * R) = Rᵀ * R + haarSign a • (Rᵀ * D * R) := by
    rw [Matrix.transpose_mul, show Cᵀ = C from halfMultiplier_transpose ..]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C C R, halfMultiplier_sq, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have ran : (C * R) * (C * R)ᵀ = C * (J * Jᵀ + L * Lᵀ) * C := by
    rw [Matrix.transpose_mul, show Cᵀ = C from halfMultiplier_transpose ..]
    simp only [Matrix.mul_assoc, R, Matrix.transpose_fromCols, ← Matrix.mul_assoc (Matrix.fromCols J L),
      Matrix.fromCols_mul_fromRows]
  have avg : (1/2 : ℝ) • (B * Bᵀ) + (1/2 : ℝ) • (E * Eᵀ) = (C * R) * (C * R)ᵀ := by
    rw [← smul_add, show B * Bᵀ + E * Eᵀ = _ from childRow_conditional_gram d a J L,
      smul_smul, ran]
    norm_num [C]
  have h := hconv.2 (psd B) (psd E) 
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [← dom, trGram, trGram B, trGram E]
  simpa only [avg, smul_eq_mul] using h

/-- The four-child trace increment dominates the centered second difference
of the parent's trace energy along its signed Gram variation. -/
theorem childRow_trace_gap_ge_midpoint (d : ℕ)
    (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hconv : ConvexOn ℝ {X : Matrix (SignedIndex d) (SignedIndex d) ℝ | X.PosSemidef}
      (fun X => (cfc f X).trace)) :
    let R := Matrix.fromCols J L
    let D := Matrix.diagonal (fun i : SignedIndex d => haarSign i.1)
    let T := Rᵀ * R
    let U := Rᵀ * D * R
    let e := fun a b => let V := childRow d a b J L; (cfc f (Vᵀ * V)).trace
    ((cfc f (T + U)).trace + (cfc f (T - U)).trace) / 2 - (cfc f T).trace ≤
      (e false false + e false true + e true false + e true true) / 4 - (cfc f T).trace := by
  intro R D T U e
  have hp := childRow_conditional_trace d false J L f hf hconv
  have hm := childRow_conditional_trace d true J L f hf hconv
  change (cfc f (T + haarSign false • U)).trace ≤ (1 / 2) * e false false + (1 / 2) * e false true at hp
  change (cfc f (T + haarSign true • U)).trace ≤ (1 / 2) * e true false + (1 / 2) * e true true at hm
  simp only [haarSign, Bool.false_eq_true, ↓reduceIte, one_smul] at hp
  simp only [haarSign, ↓reduceIte, neg_smul, one_smul, ← sub_eq_add_neg] at hm
  linarith

end TimeFrequency.DyadicTriangularHilbert

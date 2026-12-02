module

public import Triangular.Auto.OffDiagonal.Curvature
public import Triangular.Auto.OffDiagonal.EnergyConvexity
import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Tactic

public section

open Matrix Set

namespace TimeFrequency.DyadicTriangularHilbert

/-- The nonlinear part of the spectral remainder is the negative log determinant
of the translated matrix. This identity also holds at singular Gram matrices. -/
theorem trace_logRemainder {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℝ} (hh : 0 < h)
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    (cfc (logRemainder h) X).trace = X.trace / h - Real.log (h • 1 + X).det +
      Fintype.card ι * Real.log h := by
  have eqn : h • (1 - (-h⁻¹) • X) = h • (1 : Matrix ι ι ℝ) + X := by
    simp [ neg_smul, smul_smul, hh.ne']
  have pos (i : ι) : 0 < 1 - (-h⁻¹) * (hX.isHermitian.eigenvalues i) := by
    have := hX.eigenvalues_nonneg i
    rw [neg_mul, sub_neg_eq_add]
    positivity
  rw [← eqn, det_smul, hX.isHermitian.det_one_sub_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_mul (pow_ne_zero _ hh.ne') (Finset.prod_ne_zero_iff.mpr fun i _ => (pos i).ne'),
    Real.log_pow, Real.log_prod (fun i _ => (pos i).ne'), hX.isHermitian.trace_cfc,
    hX.isHermitian.trace_eq_sum_eigenvalues]
  simp only [logRemainder, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    neg_mul, sub_neg_eq_add, mul_comm h⁻¹, RCLike.ofReal_real_eq_id, id_eq]
  ring

open scoped MatrixOrder in
/-- Lower bound for the four-child gap of a single logarithmic remainder.
The reference resolvent is block diagonal in the separate domain Gram matrices. -/
theorem childRow_logRemainder_gap (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {h : ℝ} (hh : 0 < h) :
    let R := fromCols J L
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    let T := Rᵀ * R
    let U := Rᵀ * D * R
    let Z := fromBlocks (Jᵀ * J) 0 0 (Lᵀ * L)
    let W := (h • 1 + (4:ℝ) • Z)⁻¹
    let e := fun a b => let V := childRow d a b J L; (cfc (logRemainder h) (Vᵀ * V)).trace
    (W * U * W * U).trace / 2 ≤
      (e false false + e false true + e true false + e true true) / 4 - (cfc (logRemainder h) T).trace := by
  intro R D T U Z W e
  let A := h • (1 : Matrix _ _ ℝ) + T
  let V (t : ℝ) := (A + t • U)⁻¹
  have gram (t) (ht : t ∈ Icc (-1 : ℝ) 1) : (T + t • U).PosSemidef :=
    gram_segment_posSemidef d R ht
  have pos (t) (ht : t ∈ Icc (-1 : ℝ) 1) : (A + t • U).PosDef := by
    rw [show A + t • U = h • 1 + (T + t • U) by dsimp [A]; abel]
    exact (PosDef.one.smul hh).add_posSemidef (gram t ht)
  have cmp (t) (ht : t ∈ Icc (-1 : ℝ) 1) : W ≤ V t := rowGram_resolvent_comparison d J L ht hh
  have hW : W.PosSemidef := by
    have hz : Z.PosSemidef := by
      have hb := posSemidef_conjTranspose_mul_self (fromBlocks J 0 0 L)
      simpa [Z, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_multiply] using hb
    exact ((PosDef.one.smul hh).add_posSemidef (hz.smul (show (0:ℝ) ≤ 4 by norm_num))).inv.posSemidef
  have jets (t) (ht : t ∈ Icc (-1 : ℝ) 1) :=
    negLogDet_line_derivatives A U t (isUnit_iff_ne_zero.mpr (pos t ht).det_pos.ne')
  have lower (t) (ht : t ∈ Icc (-1 : ℝ) 1) : (W * U * W * U).trace ≤ (V t * U * V t * U).trace :=
    (shiftedGram_curvature_lower d R ht hh W hW (le_iff.mp (cmp t ht))).2
  have mid := midpoint_sub_ge_of_second_deriv_ge (fun t ht => (jets t ht).1) (fun t ht => (jets t ht).2) lower
  have hplus : (T + U).PosSemidef := by simpa using gram 1 (by constructor <;> norm_num)
  have hminus : (T - U).PosSemidef := by
    simpa [sub_eq_add_neg] using gram (-1) (by constructor <;> norm_num)
  have hzero : T.PosSemidef := by simpa using gram 0 (by constructor <;> norm_num)
  have eMid := childRow_trace_gap_ge_midpoint d J L (logRemainder h) (by simp [logRemainder])
    (convexOn_trace_cfc_of_convexOn (convexOn_logRemainder hh))
  apply le_trans _ eMid
  change _ ≤ ((cfc _ (T+U)).trace + (cfc _ (T-U)).trace)/2 - (cfc _ T).trace
  rw [trace_logRemainder hh hplus, trace_logRemainder hh hminus, trace_logRemainder hh hzero,
    trace_add, trace_sub]
  dsimp only [A] at mid
  simp only [neg_smul, one_smul, zero_smul, add_zero, ← sub_eq_add_neg] at mid
  rw [← add_assoc (h • (1 : Matrix _ _ ℝ)) T U, ← add_sub_assoc (h • (1 : Matrix _ _ ℝ)) T U]
  simp only [add_div, sub_div]
  linarith

end TimeFrequency.DyadicTriangularHilbert

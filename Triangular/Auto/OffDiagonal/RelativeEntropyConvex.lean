module

public import Triangular.Auto.OffDiagonal.BlockFunctionalCalculus
public import Triangular.Auto.OffDiagonal.RealMatrixCalculus
public import TauCeti.Analysis.Matrix.StrongSubadditivity
import Mathlib.Tactic

@[expose] public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι κ 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

/-- The finite trace expression for Umegaki relative entropy on positive definite matrices. -/
noncomputable def relativeEntropyTrace (A B : Matrix ι ι 𝕂) : ℝ :=
  RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace

theorem relativeEntropy_eq_coe_trace {A B : Matrix ι ι 𝕂} (hB : B.PosDef) :
    relativeEntropy A B = (relativeEntropyTrace A B : EReal) := relativeEntropy_of_posDef hB

theorem PosDef.cfc_log_pos_smul {A : Matrix ι ι 𝕂} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • A) = algebraMap ℝ _ (Real.log c) + cfc Real.log A := by
  rw [← cfc_const_add _ _ _ (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint,
    ← cfc_comp_smul c Real.log A ((A.finite_real_spectrum.image _).continuousOn _)
      hA.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  exact Real.log_mul hc.ne' (hA.isStrictlyPositive.spectrum_pos hx).ne'

theorem relativeEntropyTrace_pos_smul {A B : Matrix ι ι 𝕂} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 < c) :
    relativeEntropyTrace (c • A) (c • B) = c * relativeEntropyTrace A B := by
  simp only [relativeEntropyTrace, hA.cfc_log_pos_smul hc, hB.cfc_log_pos_smul hc,
    add_sub_add_left_eq_sub, Matrix.smul_mul, trace_smul, RCLike.smul_re]

theorem relativeEntropyTrace_blockDiagonal [Fintype κ] [DecidableEq κ]
    (A B : κ → Matrix ι ι 𝕂) (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian) :
    relativeEntropyTrace (blockDiagonal A) (blockDiagonal B) = ∑ i, relativeEntropyTrace (A i) (B i) := by
  simp only [relativeEntropyTrace, cfc_blockDiagonal_of_isHermitian A hA,
    cfc_blockDiagonal_of_isHermitian B hB, ← blockDiagonal_sub, ← blockDiagonal_mul,
    trace_blockDiagonal, map_sum, Pi.sub_apply]

/-- Joint subadditivity follows by tracing out a classical register that indexes the summands. -/
theorem relativeEntropyTrace_sum_le [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A B : κ → Matrix ι ι ℂ) (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) :
    relativeEntropyTrace (∑ i, A i) (∑ i, B i) ≤ ∑ i, relativeEntropyTrace (A i) (B i) := by
  have h₁ := posDef_blockDiagonal A hA
  have h₂ := posDef_blockDiagonal B hB
  have partialSum (M : κ → Matrix ι ι ℂ) : (blockDiagonal M).partialTraceRight = ∑ i, M i := by
    ext i j
    simp [partialTraceRight_apply, Matrix.sum_apply]
  have h := h₁.relativeEntropy_partialTraceRight_le h₂
  rwa [relativeEntropy_eq_coe_trace h₂.partialTraceRight, relativeEntropy_eq_coe_trace h₂,
    EReal.coe_le_coe_iff, relativeEntropyTrace_blockDiagonal A B (fun i => (hA i).1)
      (fun i => (hB i).1), partialSum, partialSum] at h

/-- Joint convexity, with no trace normalization of either argument. -/
theorem relativeEntropyTrace_convex_combination {A B C D : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    relativeEntropyTrace (a • A + b • C) (a • B + b • D) ≤
      a * relativeEntropyTrace A B + b * relativeEntropyTrace C D := by
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  rcases hb.eq_or_lt with rfl | hb
  · simp_all
  let X : Bool → Matrix ι ι ℂ := fun i => if i then b • C else a • A
  let Y : Bool → Matrix ι ι ℂ := fun i => if i then b • D else a • B
  have hx : ∀ i, (X i).PosDef := by rintro (_|_) <;> first | exact hA.smul ha | exact hC.smul hb
  have hy : ∀ i, (Y i).PosDef := by rintro (_|_) <;> first | exact hB.smul ha | exact hD.smul hb
  simpa [X, Y, Fintype.sum_bool, relativeEntropyTrace_pos_smul hA hB ha,
    relativeEntropyTrace_pos_smul hC hD hb, add_comm] using relativeEntropyTrace_sum_le X Y hx hy

theorem relativeEntropyTrace_ofReal {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    relativeEntropyTrace (ofRealStarAlgHom A) (ofRealStarAlgHom B) = relativeEntropyTrace A B := by
  simp only [relativeEntropyTrace, ← hA.ofReal_cfc, ← hB.ofReal_cfc, ← map_sub, ← map_mul,
    trace_ofRealStarAlgHom, RCLike.re_to_complex, Complex.ofReal_re, RCLike.re_to_real]

theorem relativeEntropyTrace_convex_combination_real {A B C D : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    relativeEntropyTrace (a • A + b • C) (a • B + b • D) ≤
      a * relativeEntropyTrace A B + b * relativeEntropyTrace C D := by
  have herm {U V : Matrix ι ι ℝ} (hu : U.PosDef) (hv : V.PosDef) :
      (a • U + b • V).IsHermitian :=
    (hu.isHermitian.smul (IsSelfAdjoint.all a)).add (hv.isHermitian.smul (IsSelfAdjoint.all b))
  have h := relativeEntropyTrace_convex_combination hA.ofReal hB.ofReal hC.ofReal hD.ofReal ha hb hab
  rw [← map_smul, ← map_smul, ← map_add, ← map_smul, ← map_smul, ← map_add,
    relativeEntropyTrace_ofReal (herm hA hC) (herm hB hD),
    relativeEntropyTrace_ofReal hA.1 hB.1, relativeEntropyTrace_ofReal hC.1 hD.1] at h
  exact h

end Matrix

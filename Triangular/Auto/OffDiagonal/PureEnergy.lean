module

public import Triangular.Auto.OffDiagonal.MixedEnergy
public import Triangular.Auto.OffDiagonal.ChildEnergy
import Mathlib.Tactic

public section

open Matrix

namespace TimeFrequency.DyadicTriangularHilbert

/-- The squared Frobenius norm of the signed Gram is paid for by the four-child
increment of the fourth-power singular value sum. -/
theorem signedGram_sq_le_child_gap (d : ℕ) (J : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    let U := Jᵀ * D * J
    let E := fun a b => ((childRangeGram d a b J)^2).trace
    (Uᵀ*U).trace ≤ (E false false + E false true + E true false + E true true) / 4 -
      ((Jᵀ*J)^2).trace := by
  intro D U E
  let P := Jᵀ*J
  let C := halfMultiplier d
  have hU : Uᵀ = U := by simp [U,D,Matrix.transpose_mul,Matrix.mul_assoc]
  have cond (a) : (((C a * J)ᵀ * (C a * J))^2).trace ≤ (E a false + E a true)/2 := by
    let X := childRangeGram d a false J
    let Y := childRangeGram d a true J
    have sym (b) : (childRangeGram d a b J)ᵀ = childRangeGram d a b J := by simp [childRangeGram, Matrix.transpose_mul]
    have nn := (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg
    have avg : (1/2 : ℝ) • (X+Y) = (C a * J) * (C a * J)ᵀ := childRangeGram_avg d a false J
    let W := C a * J
    have swap : ((Wᵀ*W)^2).trace = ((W*Wᵀ)^2).trace := by
      rw [sq, sq, Matrix.mul_assoc Wᵀ W (Wᵀ*W), trace_mul_comm Wᵀ]
      simp only [Matrix.mul_assoc]
    rw [show (((C a * J)ᵀ * (C a * J))^2).trace = _ from swap, ← avg]
    change _ ≤ ((X^2).trace + (Y^2).trace)/2
    simp only [sq, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.mul_add, trace_add]
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, show Xᵀ = X from sym false,
      show Yᵀ = Y from sym true, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at nn
    linarith
  have hp := cond false
  have hm := cond true
  rw [show (C false * J)ᵀ*(C false * J) = P+U by simpa [P,U,D,C,haarSign] using halfMultiplier_gram_product d false J J] at hp
  rw [show (C true * J)ᵀ*(C true * J) = P-U by simpa [P,U,D,C,haarSign,sub_eq_add_neg] using halfMultiplier_gram_product d true J J] at hm
  change _ ≤ _ - (P^2).trace
  rw [hU]
  simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub] at hp hm ⊢
  linarith

end TimeFrequency.DyadicTriangularHilbert

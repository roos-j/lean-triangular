module

public import Triangular.Auto.OffDiagonal.TraceLipschitz
public import Triangular.Auto.OffDiagonal.GramTrace
import Mathlib.Tactic

public section

open scoped MatrixOrder

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem projection_complement {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (h : Aᵀ = A) (hs : A*A = A) : (1-A).PosSemidef := by
  have g := posSemidef_conjTranspose_mul_self (1-A)
  simpa [conjTranspose_eq_transpose_of_trivial, transpose_sub, h, Matrix.sub_mul, Matrix.mul_sub, hs] using g

private theorem real_domainGram_psd {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : (Aᵀ*A).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self A

theorem PosSemidef.eigenvalues_le_of_le_smul_one {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    {M : ℝ} (h : A.PosSemidef) (hc : A ≤ M • 1) (i : α) : h.1.eigenvalues i ≤ M := by
  apply (cfc_le_algebraMap_iff (fun x : ℝ => x) M A (A.finite_real_spectrum.continuousOn _)
    h.1.isSelfAdjoint).mp _ _ (h.1.eigenvalues_mem_spectrum_real i)
  rwa [cfc_id' ℝ A h.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- Two-sided orthogonal compression decreases a monotone spectral trace of a Gram.
The loss is bounded by the squared Frobenius mass removed times the scalar Lipschitz constant. -/
theorem trace_cfc_gram_compression (R : Matrix ι κ ℝ) (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ)
    (hP : P.IsHermitian) (pP : P*P = P) (hQ : Q.IsHermitian) (pQ : Q*Q = Q)
    {M L : ℝ} (hM : 0 ≤ M) (hdom : Rᵀ*R ≤ M • 1) (hran : R*Rᵀ ≤ M • 1)
    (f : ℝ → ℝ) (h₀ : f 0 = 0)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ M → 0 ≤ f y - f x ∧ f y - f x ≤ L * (y-x)) :
    let T := P * R * Q
    let loss := (cfc f (Rᵀ*R)).trace - (cfc f (Tᵀ*T)).trace
    0 ≤ loss ∧ loss ≤ L * ((R-T)ᵀ*(R-T)).trace := by
  intro T loss
  let W := R * Q
  have tp : Pᵀ = P := hP.eq
  have tq : Qᵀ = Q := hQ.eq
  have ranW : W*Wᵀ ≤ R*Rᵀ := by
    apply le_iff.mpr
    have h := (projection_complement tq pQ).mul_mul_conjTranspose_same R
    simpa [W, Matrix.transpose_mul, tq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Q, pQ] using h
  have domT : Tᵀ*T ≤ Wᵀ*W := by
    apply le_iff.mpr
    have h := (projection_complement tp pP).conjTranspose_mul_mul_same W
    rw [show T = P * W from Matrix.mul_assoc ..]
    simpa [Matrix.transpose_mul, tp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P, pP] using h
  have capW : Wᵀ*W ≤ M • 1 := by
    have h := (le_iff.mp hdom).conjTranspose_mul_mul_same Q
    have h' : (M • Q - Wᵀ*W).PosSemidef := by
      simpa [W, Matrix.transpose_mul, tq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, pQ, Matrix.mul_assoc] using h
    apply le_iff.mpr
    convert! ((projection_complement tq pQ).smul hM).add h' using 1
    module
  have hR : (R*Rᵀ).PosSemidef := by simpa using real_domainGram_psd Rᵀ
  have hW : (W*Wᵀ).PosSemidef := by simpa using real_domainGram_psd Wᵀ
  have a := trace_cfc_sub_bounds hW hR ranW (PosSemidef.eigenvalues_le_of_le_smul_one hR hran) f hf
  have b := trace_cfc_sub_bounds (real_domainGram_psd T) (real_domainGram_psd W) domT (PosSemidef.eigenvalues_le_of_le_smul_one (real_domainGram_psd W) capW) f hf
  have swap (A : Matrix ι κ ℝ) : (cfc f (A*Aᵀ)).trace = (cfc f (Aᵀ*A)).trace := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (trace_cfc_conjTranspose_mul_eq A f h₀).symm
  simp only [swap, trace_sub, trace_mul_comm R Rᵀ, trace_mul_comm W Wᵀ] at a
  rw [trace_sub] at b
  have ip : (Rᵀ*T).trace = (Tᵀ*T).trace := by
    have spin : (Rᵀ*T).trace = (Q * (Rᵀ * P * R)).trace := by
      rw [← trace_mul_comm _ Q]
      simp [T, Matrix.mul_assoc]
    rw [spin]
    dsimp [T]
    simp only [Matrix.transpose_mul, tq, tp]
    rw [show Q * (Rᵀ*P) * (P*R*Q) = (Q*(Rᵀ*P*R))*Q by
      simp [Matrix.mul_assoc, ← Matrix.mul_assoc P P, pP]]
    rw [trace_mul_cycle Q _ Q, pQ]
  have ortho : ((R-T)ᵀ*(R-T)).trace = (Rᵀ*R).trace - (Tᵀ*T).trace := by
    have cross : (Tᵀ*R).trace = (Rᵀ*T).trace := by rw [← trace_transpose, Matrix.transpose_mul, transpose_transpose]
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, cross, ip]
    ring
  rw [ortho]
  dsimp only [loss]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

end Matrix

module

public import TauCeti.Analysis.Matrix.SingularValues
public import Triangular.Auto.OffDiagonal.SpectralBasisWeights
import Mathlib.Tactic

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A simultaneous choice of left and right singular bases, including the
zero singular subspaces. Indices need not be ordered by singular value. -/
structure RealSingularFrame (A : Matrix ι ι ℝ) where
  left : Matrix ι ι ℝ
  right : Matrix ι ι ℝ
  value : ι → ℝ
  nonneg : ∀ i, 0 ≤ value i
  left_orthogonal : left * leftᵀ = 1
  right_orthogonal : right * rightᵀ = 1
  factor : A = left * diagonal value * rightᵀ

namespace RealSingularFrame

theorem exists_frame (A : Matrix ι ι ℝ) : Nonempty (RealSingularFrame A) := by
  let e := Fintype.equivFin ι
  let φ := reindexAlgEquiv ℝ ℝ e
  obtain ⟨U,V,h⟩ := exists_unitary_mul_diagonal_mul_unitary (φ A)
  let U' := (U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)
  let V' := (V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)
  let σ (i : Fin (Fintype.card ι)) := (toEuclideanLin (φ A)).singularValues i
  have hval : ∀ i, 0 ≤ σ i := fun i => (toEuclideanLin (φ A)).singularValues_nonneg i
  have ht (M : Matrix (Fin (Fintype.card ι)) _ ℝ) : φ.symm Mᵀ = (φ.symm M)ᵀ := rfl
  refine ⟨⟨φ.symm U', (φ.symm V')ᵀ, σ ∘ e, fun i => hval _, ?_, ?_, ?_⟩⟩
  · rw [← ht,← map_mul,show U' * U'ᵀ = 1 by
      simpa only [U',star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
        ((Matrix.mem_unitaryGroup_iff.mp U.property)),map_one]
  · rw [Matrix.transpose_transpose,← ht,← map_mul,show V'ᵀ*V' = 1 by
      simpa only [V',star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
        ((Matrix.mem_unitaryGroup_iff'.mp V.property)),map_one]
  · have hd : φ.symm (diagonal σ) = diagonal (σ ∘ e) := submatrix_diagonal_equiv σ e
    change φ A = U' * diagonal σ * V' at h
    simpa only [AlgEquiv.symm_apply_apply,map_mul,hd,Matrix.transpose_transpose] using congrArg φ.symm h

variable {A : Matrix ι ι ℝ}

open scoped Matrix.Norms.L2Operator in
theorem value_le_opNorm (S : RealSingularFrame A) (i : ι) : S.value i ≤ ‖A‖ := by
  have mem {U : Matrix ι ι ℝ} (hU : U*Uᵀ = 1) : U ∈ unitary (Matrix ι ι ℝ) := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using hU
  conv_rhs => rw [S.factor]
  rw [CStarRing.norm_mul_mem_unitary _ (mem (by
      rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp S.right_orthogonal)),
    CStarRing.norm_mem_unitary_mul _ (mem S.left_orthogonal),Matrix.l2_opNorm_diagonal]
  simpa only [Real.norm_of_nonneg (S.nonneg i)] using norm_le_pi_norm S.value i

def transpose (S : RealSingularFrame A) : RealSingularFrame Aᵀ where
  left := S.right
  right := S.left
  value := S.value
  nonneg := S.nonneg
  left_orthogonal := S.right_orthogonal
  right_orthogonal := S.left_orthogonal
  factor := by simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,Matrix.mul_assoc]
    using congrArg Matrix.transpose S.factor

noncomputable def scale (S : RealSingularFrame A) (r : ℝ) (hr : 0 ≤ r) : RealSingularFrame (r • A) where
  left := S.left
  right := S.right
  value i := r * S.value i
  nonneg i := mul_nonneg hr (S.nonneg i)
  left_orthogonal := S.left_orthogonal
  right_orthogonal := S.right_orthogonal
  factor := by
    conv_lhs => rw [S.factor]
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
    rfl

noncomputable def domainBasis (S : RealSingularFrame A) : RealSpectralBasis (Aᵀ*A) where
  basis := S.right
  values i := S.value i ^ 2
  orthogonal := S.right_orthogonal
  diagonalizes := by
    have ho : S.leftᵀ * S.left = 1 := mul_eq_one_comm.mp S.left_orthogonal
    conv_lhs => rw [S.factor]
    simp only [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.transpose_transpose]
    rw [show S.right * (diagonal S.value * S.leftᵀ) * (S.left * diagonal S.value * S.rightᵀ) =
      S.right * (diagonal S.value * (S.leftᵀ*S.left) * diagonal S.value) * S.rightᵀ by simp only [Matrix.mul_assoc],
      ho,Matrix.mul_one,Matrix.diagonal_mul_diagonal]
    simp only [sq]

end RealSingularFrame
end Matrix

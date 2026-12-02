module

public import Triangular.Auto.OffDiagonal.SpectralTrace
public import Triangular.Auto.OffDiagonal.SmallSingularTrace
public import Triangular.Auto.OffDiagonal.RealSingularFrame
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gramSpectralBasis (J : Matrix ι ι ℝ) : RealSpectralBasis (Jᵀ*J) where
  basis := gramBasis J
  values := gramValues J
  orthogonal := (gramBasis_diagonalization J).1
  diagonalizes := (gramBasis_diagonalization J).2.2

/-- Keep singular values at most one, including the boundary. -/
def smallValue (a : ℝ) := if a ≤ 1 then a else 0

private def bandWeight (x y : ℝ) :=
  if (0 < x ∧ x ≤ 1) ∧ (0 < y ∧ y ≤ 1) then (√x+√y)⁻¹ else 0

private theorem bandWeight_mul_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (v : ℝ) :
    bandWeight (x^2) (y^2) * (x*v*y)^2 =
      smallPairWeight (smallValue x) (smallValue y) * v^2 := by
  have ex : x^2 ≤ 1 ↔ x ≤ 1 := by constructor <;> intro h <;> nlinarith
  have ey : y^2 ≤ 1 ↔ y ≤ 1 := by constructor <;> intro h <;> nlinarith
  rcases hx.eq_or_lt with rfl|hx
  · simp [bandWeight,smallPairWeight,smallValue]
  rcases hy.eq_or_lt with rfl|hy
  · simp [bandWeight,smallPairWeight,smallValue]
  by_cases h₁ : x ≤ 1 <;> by_cases h₂ : y ≤ 1 <;>
    simp [bandWeight,ex,ey,Real.sqrt_sq hx.le,Real.sqrt_sq hy.le,smallPairWeight,smallValue,
      h₁,h₂,sq_pos_of_pos hx,sq_pos_of_pos hy,div_eq_mul_inv]
  ring

/-- The square-root energy gap in a prescribed pair of singular systems. The
choice at a repeated eigenvalue may differ at the two ends of an edge. -/
theorem smallPairWeight_le_gap (d : ℕ) {J L : Matrix (SignedIndex d) (SignedIndex d) ℝ}
    (S : RealSingularFrame J) (T : RealSingularFrame L) :
    let D := signMatrix d
    ∑ i, ∑ j, smallPairWeight (smallValue (S.value i)) (smallValue (T.value j)) *
      ((S.leftᵀ*D*T.left) i j)^2 ≤ 200 * rowGap d J L smallEnergy := by
  intro D
  let Z := Jᵀ*D*L
  have coord : S.rightᵀ*Z*T.right = diagonal S.value * (S.leftᵀ*D*T.left) * diagonal T.value := by
    unfold Z
    conv_lhs => lhs; rhs; rw [S.factor,T.factor]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose]
    calc
      _ = (S.rightᵀ*S.right) * diagonal S.value * (S.leftᵀ*D*T.left) * diagonal T.value *
          (T.rightᵀ*T.right) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.mp S.right_orthogonal,mul_eq_one_comm.mp T.right_orthogonal,
        Matrix.one_mul,Matrix.mul_one]
  have h := smallEnergy_gap d J L
  dsimp only at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 200))
  calc
    _ = ∑ i, ∑ j, bandWeight (S.domainBasis.values i) (T.domainBasis.values j) *
        ((S.domainBasis.basisᵀ*Z*T.domainBasis.basis) i j)^2 := by
      change _ = ∑ i, ∑ j, bandWeight ((S.value i)^2) ((T.value j)^2) * ((S.rightᵀ*Z*T.right) i j)^2
      rw [coord]
      simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,bandWeight_mul_sq (S.nonneg _) (T.nonneg _)]
    _ ≤ _ := by
      apply le_of_eq
      rw [S.domainBasis.weighted_entries_eq (gramSpectralBasis J) T.domainBasis (gramSpectralBasis L)]
      simp only [smallIndices,sum_filter,gramSpectralBasis,bandWeight,Finset.mul_sum,Finset.sum_div,
        _root_.mul_inv_rev]
      apply sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < gramValues J i ∧ gramValues J i ≤ 1
      · simp only [hi,true_and,ite_true]
        rw [Finset.sum_div,Finset.mul_sum]
        apply sum_congr rfl fun j _ => ?_
        by_cases hj : 0 < gramValues L j ∧ gramValues L j ≤ 1 <;>
          simp [hj,mixedGram,D,Z,signMatrix]
        ring
      · simp [hi]

/-- Reconstruction retaining only singular values at most one. -/
def smallBandMatrix {A : Matrix ι ι ℝ} (S : RealSingularFrame A) :=
  S.left * diagonal (smallValue ∘ S.value) * S.rightᵀ

private theorem overlap_orthogonal {P Q D : Matrix ι ι ℝ}
    (hP : P*Pᵀ = 1) (hQ : Q*Qᵀ = 1) (hD : Dᵀ*D = 1) :
    (Pᵀ*D*Q)ᵀ*(Pᵀ*D*Q) ≤ 1 := by
  apply le_of_eq
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = Qᵀ * (Dᵀ * (P*Pᵀ) * D) * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP,Matrix.mul_one,hD,Matrix.mul_one,mul_eq_one_comm.mp hQ]

/-- The triangular trace truncated at singular value one is paid for by the
three *untruncated* four-child energies, all on the same square. -/
theorem smallBand_trace_le_gaps (d : ℕ) {A B C : Matrix (SignedIndex d) (SignedIndex d) ℝ}
    (S : RealSingularFrame A) (U : RealSingularFrame B) (V : RealSingularFrame C) :
    let D := signMatrix d
    |(D * smallBandMatrix V * D * smallBandMatrix S * D * smallBandMatrix U).trace| ≤
      400 * (rowGap d Aᵀ B smallEnergy + rowGap d Bᵀ C smallEnergy + rowGap d Cᵀ A smallEnergy) := by
  intro D
  let X := S.rightᵀ * D * U.left
  let Y := U.rightᵀ * D * V.left
  let Z := V.rightᵀ * D * S.left
  let a := smallValue ∘ S.value
  let b := smallValue ∘ U.value
  let c := smallValue ∘ V.value
  let P := D * smallBandMatrix V * D * S.left
  let Q := diagonal a * S.rightᵀ * D * smallBandMatrix U
  have eq : (D * smallBandMatrix V * D * smallBandMatrix S * D * smallBandMatrix U).trace =
      (diagonal a * X * (diagonal b * Y) * (diagonal c * Z)).trace := by
    calc
      _ = (P*Q).trace := by simp only [P,Q,a,smallBandMatrix,Matrix.mul_assoc]
      _ = (Q*P).trace := trace_mul_comm ..
      _ = _ := by simp only [P,Q,X,Y,Z,a,b,c,smallBandMatrix,Matrix.mul_assoc]
  rw [eq]
  have ex : (diagonal a * X * (diagonal b * Y) * (diagonal c * Z)).trace =
      ∑ k, ∑ i, ∑ j, a k*b i*c j*X k i*Y i j*Z j k := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.trace,Matrix.diag_apply]
    congr 1 with k
    rw [Matrix.mul_apply]
    apply sum_congr rfl fun i _ => ?_
    rw [Matrix.diagonal_mul,Matrix.mul_apply,Finset.mul_sum]
    apply sum_congr rfl fun j _ => ?_
    simp only [Matrix.diagonal_mul]
    ring
  rw [ex]
  have nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ smallValue x := by unfold smallValue; split <;> positivity
  have cap := signMatrix_orthogonal d
  have h := small_singular_cyclic_bound a b c X Y Z (fun i => nn (S.nonneg i))
    (fun i => nn (U.nonneg i)) (fun i => nn (V.nonneg i))
    (overlap_orthogonal S.right_orthogonal U.left_orthogonal cap)
    (overlap_orthogonal U.right_orthogonal V.left_orthogonal cap)
    (overlap_orthogonal V.right_orthogonal S.left_orthogonal cap)
  apply h.trans
  have hX := smallPairWeight_le_gap d S.transpose U
  have hY := smallPairWeight_le_gap d U.transpose V
  have hZ := smallPairWeight_le_gap d V.transpose S
  change (∑ k, ∑ i, smallPairWeight (a k) (b i) * X k i ^ 2) ≤ _ at hX
  change (∑ i, ∑ j, smallPairWeight (b i) (c j) * Y i j ^ 2) ≤ _ at hY
  change (∑ j, ∑ k, smallPairWeight (c j) (a k) * Z j k ^ 2) ≤ _ at hZ
  linarith only [hX,hY,hZ]

end
end TimeFrequency.DyadicTriangularHilbert

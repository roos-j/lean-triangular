module

public import Triangular.Auto.OffDiagonal.CentralEnergy
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem small_rowEnergy_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (R : Matrix ι κ ℝ) : 0 ≤ rowEnergy smallEnergy R := by
  have ps : (Rᵀ*R).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self R
  rw [rowEnergy,ps.1.trace_cfc]
  apply sum_nonneg
  intro i _
  simpa using (smallEnergy_increment (le_refl (0:ℝ)) (ps.eigenvalues_nonneg i)).1

theorem smallStar_projection_loss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (J K V : Matrix ι ι ℝ)
    (hK : K = maskProjection s * J * maskProjection t) (hV : maskProjection s * V = V) :
    rowEnergy smallEnergy (fromCols J V) - rowEnergy smallEnergy (fromCols K V) ≤
      2 * ((J-K)ᵀ*(J-K)).trace := by
  let R := fromCols J V
  have h := (rowStar_mask_loss s t J V hV (sq_nonneg ‖R‖) R.transpose_mul_le_opNorm_sq R.mul_transpose_le_opNorm_sq
    smallEnergy smallEnergy_zero (fun x y hx hxy _ => smallEnergy_increment hx hxy)).2
  rw [← hK] at h
  apply h.trans_eq
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases he : i ∈ s ∧ j ∈ t <;> simp [hK,maskProjection_apply,he,sq]

/-- At the masked vertex the incident ancillary edge is supported on the
retained rows, as follows from its physical fiber-density restriction. -/
theorem retained_gridEdge (d : ℕ) (q : Tile) (col : Bool) (E D) (s t r : ℝ) (g : ℕ × ℕ → ℝ)
    (hg : ∀ p, g p ≠ 0 → fiberDensity (if col then E else E.image Prod.swap) D p ≤
      (if col then s else t)) :
    let P := if col then retainedFibers E D d q.third q.second s
      else retainedFibers (E.image Prod.swap) D d q.second q.third t
    let V := (gridEdge (if col then 1 else 2) d q r g)ᵀ
    maskProjection P * V = V := by
  intro P V
  ext i j
  rw [maskProjection,diagonal_mul]
  by_cases hi : i ∈ P
  · simp [hi]
  · simp only [hi,ite_false,zero_mul]
    by_contra h
    have nz : g (projectedAtomPair (if col then 1 else 2) d q j i) ≠ 0 := by
      intro hzero
      exact h (by simp [V,gridEdge,hzero])
    apply hi
    cases col
    · exact mem_retainedFibers_of_density_le _ _ _ q.first q.second j i (hg _ nz)
    · simpa only [P,↓reduceIte,Tile.first_xor_third] using
        mem_retainedFibers_of_density_le _ _ _ q.first q.third j i (hg _ nz)

/-- The local small-singular-value energy of a masked edge and its
incident ancillary edge, in either orientation. -/
def endpointStar {ι : Type*} [Fintype ι] [DecidableEq ι] (col : Bool) (A G : Matrix ι ι ℝ) :=
  rowEnergy smallEnergy (fromCols (if col then Aᵀ else A) Gᵀ)

theorem native_smallStar_loss (d : ℕ) (q : Tile) (col : Bool) (E D) (s t a r : ℝ) (ha : 0 ≤ a)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ 1)
    (hg : ∀ p, g p ≠ 0 → fiberDensity (if col then E else E.image Prod.swap) D p ≤
      (if col then s else t)) :
    let R := fun e => retainedSquares E D e s t
    let J := maskedGridEdge d (d+2) q E D s t a f
    let K := maskedGridEdge d (d+1) q E D s t a f
    let G := gridEdge (if col then 1 else 2) d q r g
    endpointStar col J G - endpointStar col K G ≤ 2*a^2 *
      ((localSupportAtoms 0 d q (R (d+2) \ R (d+1))).card * (((2:ℝ)^(d+1))⁻¹)^2) := by
  intro R J K G
  let rows := retainedFibers (E.image Prod.swap) D d q.second q.third t
  let cols := retainedFibers E D d q.third q.second s
  have proj : K = maskProjection rows * J * maskProjection cols := maskedGridEdge_tighten ..
  have hV := retained_gridEdge d q col E D s t r g hg
  have diff := maskedGridEdge_change d q E D s t a ha f hf
  have mass := (discarded_entry_sums (J-K) _ (by positivity : 0 ≤ ((2:ℝ)^(d+1))⁻¹) diff).2
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (by norm_num))
  cases col
  · exact smallStar_projection_loss rows cols J K Gᵀ proj hV
  · have pT : Kᵀ = maskProjection cols * Jᵀ * maskProjection rows := by
      rw [proj,transpose_mul,transpose_mul,← Matrix.mul_assoc]
      simp only [maskProjection,diagonal_transpose]
    have h := smallStar_projection_loss cols rows Jᵀ Kᵀ Gᵀ pT hV
    rwa [← transpose_sub,transpose_transpose,trace_mul_comm] at h

end TimeFrequency.DyadicTriangularHilbert

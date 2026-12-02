module

public import Triangular.Auto.OffDiagonal.ChildPadding
public import Triangular.Auto.OffDiagonal.LayerEnergySum
public import Triangular.Auto.OffDiagonal.Extraction
public import Triangular.Auto.OffDiagonal.LayerPureEnergy
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem nativeHalfEdge_transpose (d : ℕ) (a b : Bool)
    (A : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ) :
    nativeHalfEdge d a b Aᵀ = (nativeHalfEdge d b a A)ᵀ := by
  simp only [nativeHalfEdge,transpose_submatrix,Matrix.transpose_mul,halfMultiplier_transpose,Matrix.mul_assoc]

/-- The energy of each of the four compressed parent-basis Grams agrees
with the actual child tile's energy using the inherited mask. The central
and neighbouring bits determine the first-coordinate bit by XOR. -/
theorem child_mixed_energy_physical (m : ℤ) (d : ℕ) (q : Tile) (column u v : Bool) (E D)
    (s t : ℝ) (f g : ℕ × ℕ → ℝ) :
    let A := maskedGridEdge (d+1) (d+2) q E D s t (8*√(s*t))⁻¹ f
    let J := if column then Aᵀ else A
    let G := gridEdge (if column then 1 else 2) (d+1) q (√(if column then s else t)) g
    mixedEnergy (s*t) (childRangeGram (d+1) u v J) (childRangeGram (d+1) u (xor u v) Gᵀ) =
      layerMixedEnergy m column 1 E D s t f g (m+d+1)
        (q.child (xor u v) (if column then v else u)) := by
  let kernel := fun p => if p ∈ retainedSquares E D (d+2) s t then f p else 0
  let gain := (8*√(s*t))⁻¹
  let b := if column then v else u
  have hA := gridEdge_child 0 d q (xor u v) b gain kernel
  have hG := gridEdge_child (if column then 1 else 2) d q (xor u v) b (√(if column then s else t)) g
  change _ = nativeHalfEdge d _ _ _ at hA hG
  dsimp only
  rw [layerMixedEnergy_at,mixedEnergy_child_eq_native]
  cases column
  · cases u <;> cases v <;> exact congrArg₂ (mixedEnergy (s*t))
      (congrArg (fun Z : Matrix (SignedIndex d) _ ℝ => Z*Zᵀ) hA.symm)
      (by rw [nativeHalfEdge_transpose,Matrix.transpose_transpose]; exact
        congrArg (fun Z : Matrix (SignedIndex d) _ ℝ => Zᵀ*Z) hG.symm)
  · cases u <;> cases v <;>
      simp only [↓reduceIte,vertexMixedEnergy,nativeHalfEdge_transpose,transpose_transpose] <;>
      exact congrArg₂ (mixedEnergy (s*t))
        (congrArg (fun Z : Matrix (SignedIndex d) _ ℝ => Zᵀ*Z) hA.symm)
        (congrArg (fun Z : Matrix (SignedIndex d) _ ℝ => Zᵀ*Z) hG.symm)

/-- The four old child energies in the resolvent/extraction bound are precisely
the four summands of the physical forest gap, at either endpoint. -/
theorem four_child_mixed_sum (m : ℤ) (d : ℕ) (q : Tile) (column : Bool) (E D)
    (s t : ℝ) (f g : ℕ × ℕ → ℝ) :
    let A := maskedGridEdge (d+1) (d+2) q E D s t (8*√(s*t))⁻¹ f
    let J := if column then Aᵀ else A
    let G := gridEdge (if column then 1 else 2) (d+1) q (√(if column then s else t)) g
    let e := fun u v => mixedEnergy (s*t) (childRangeGram (d+1) u v J)
      (childRangeGram (d+1) u (xor u v) Gᵀ)
    e false false + e false true + e true false + e true true =
      ∑ b : Bool × Bool, layerMixedEnergy m column 1 E D s t f g (m+d+1) (q.child b.1 b.2) := by
  intro A J G e
  have h u v : e u v = _ := child_mixed_energy_physical m d q column u v E D s t f g
  simp only [h,Fintype.sum_prod_type,Fintype.sum_bool]
  cases column <;> simp <;> ring

theorem child_quartic_eq_native (d : ℕ) (a b : Bool)
    (J : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ) :
    ((childRangeGram (d+1) a b J)^2).trace = quarticEnergy (nativeHalfEdge d a b J) := by
  let e := childSumEquiv d a
  let X := childRangeGram (d+1) a b J
  let W := nativeHalfEdge d a b J
  change (X^2).trace = quarticEnergy W
  have tr : (X^2).trace = ((X^2).submatrix e e).trace := (e.sum_comp (fun i => (X^2) i i)).symm
  have hb := childRangeGram_reorder d a b J
  change X.submatrix e e = fromBlocks (W*Wᵀ) 0 0 (0 : Matrix (SignedIndex d) _ ℝ) at hb
  rw [tr,sq,← submatrix_mul_equiv X X e e e,hb,fromBlocks_multiply,← quarticEnergy_transpose W]
  simp [quarticEnergy,sq,Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type]

theorem four_child_quartic_sum (m : ℤ) (d : ℕ) (q : Tile) (column : Bool) (E D)
    (s t : ℝ) (f : ℕ × ℕ → ℝ) :
    let A := maskedGridEdge (d+1) (d+2) q E D s t (8*√(s*t))⁻¹ f
    let J := if column then Aᵀ else A
    let en := fun u v => ((childRangeGram (d+1) u v J)^2).trace
    en false false + en false true + en true false + en true true =
      ∑ b : Bool × Bool, layerQuarticEnergy m 1 E D s t f (m+d+1) (q.child b.1 b.2) := by
  intro A J en
  have point u v : en u v = layerQuarticEnergy m 1 E D s t f (m+d+1)
      (q.child (xor u v) (if column then v else u)) := by
    have h := gridEdge_child 0 d q (xor u v) (if column then v else u) (8*√(s*t))⁻¹
      (fun p => if p ∈ retainedSquares E D (d+2) s t then f p else 0)
    change _ = nativeHalfEdge d _ _ _ at h
    dsimp only [en]
    rw [child_quartic_eq_native,layerQuarticEnergy_at]
    cases column
    · cases u <;> cases v <;> exact congrArg quarticEnergy h.symm
    · cases u <;> cases v <;> simp only [J,↓reduceIte,nativeHalfEdge_transpose,quarticEnergy_transpose] <;>
        exact congrArg quarticEnergy h.symm
  simp only [point,Fintype.sum_prod_type,Fintype.sum_bool]
  cases column <;> simp <;> ring

/-- The Hilbert–Schmidt mass of the signed mixed Gram, with the Haar sign
at the chosen endpoint of the masked edge. -/
def signedMixedMass (m : ℤ) (column : Bool) (E : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (s t : ℝ) (f g : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  let A := maskedGridEdge d (d+1) q E D s t (8*√(s*t))⁻¹ f
  let J := if column then Aᵀ else A
  let G := gridEdge (if column then 1 else 2) d q (√(if column then s else t)) g
  let V := Jᵀ * diagonal (fun i : SignedIndex d => haarSign i.1) * Gᵀ
  (Vᵀ*V).trace

/-- The extracted mixed Gram on a physical tile is bounded by its actual
mixed and fourth-power increments, with the inherited child masks. -/
theorem signedMixedMass_le_gaps (m : ℤ) (d n : ℕ) (q : Tile) (column : Bool) (E D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1) (hd : d+2 ∈ D)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) (hg : ∀ p, |g p| ≤ 1) :
    let k := m + (d+1:ℕ) + 1
    let gap := fun (e : ℕ → ℤ → Tile → ℝ) =>
      (∑ b : Bool × Bool, e 1 (m+d+1) (q.child b.1 b.2))/4 - e 0 k q
    signedMixedMass m column E D s t f g k q ≤ ((n:ℝ)+1)^2 *
      (2*gap (fun o => layerMixedEnergy m column o E D s t f g) +
        8*((1/16:ℝ)^n)^2*gap (fun o => layerQuarticEnergy m o E D s t f)) := by
  intro k gap
  let A := maskedGridEdge (d+1) (d+2) q E D s t (8*√(s*t))⁻¹ f
  let J := if column then Aᵀ else A
  let u := if column then s else t
  let v : Fin 3 := if column then 1 else 2
  let G := gridEdge v (d+1) q (√u) g
  let L := Gᵀ
  have trNorm (W : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ) : ‖Wᵀ‖ = ‖W‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  have hJ : ‖J‖ ≤ 1/8 := by
    have ha := maskedGridEdge_norm_le (d+1) q E D hs ht hd f hf
    cases column <;> simpa [J,A,trNorm] using ha
  have hu : u ≤ 1 := by cases column <;> first | exact hs' | exact ht'
  have hL : ‖L‖ ≤ 1 := by
    dsimp only [L]
    rw [trNorm]
    exact (gridEdge_norm_le v (d+1) q (Real.sqrt_nonneg u) g hg).trans
      ((Real.sqrt_le_iff).mpr ⟨zero_le_one,by simpa using hu⟩)
  have hN : ‖Jᵀ*L‖ ≤ 1 := by
    apply (norm_mul_le ..).trans
    rw [trNorm]
    exact (mul_le_mul hJ hL (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have capN := (Jᵀ*L).mul_transpose_le_opNorm_sq.trans (smul_le_smul_of_nonneg_right
    (show ‖Jᵀ*L‖^2 ≤ 1 by nlinarith [mul_self_le_mul_self (norm_nonneg _) hN]) zero_le_one)
  have capJ := (endpoint_gram_cap true J (hJ.trans (by norm_num))).2.1
  have old u v : (1-childRangeGram (d+1) u v J).PosDef :=
    (endpoint_gram_cap false _ ((child_edge_opNorm_le (d+1) u v J).trans (by linarith))).2.2
  have mix := mixedEnergy_extraction (d+1) n J L (mul_pos hs ht) old capJ (by simpa using capN)
  have pure := signedGram_sq_le_child_gap (d+1) J
  dsimp only at mix pure
  rw [four_child_mixed_sum m d q column E D s t f g] at mix
  rw [four_child_quartic_sum m d q column E D s t f] at pure
  have ej : ((Jᵀ*J)^2).trace = layerQuarticEnergy m 0 E D s t f k q := by
    rw [layerQuarticEnergy_at]
    change quarticEnergy J = quarticEnergy A
    cases column
    · rfl
    · exact quarticEnergy_transpose A
  rw [ej] at pure
  have em : mixedEnergy (s*t) (J*Jᵀ) (L*Lᵀ) = layerMixedEnergy m column 0 E D s t f g k q := by
    rw [layerMixedEnergy_at]
    cases column <;> simp [J,L,vertexMixedEnergy,G,A,u,v]
  rw [em] at mix
  let F := fun l : ℕ =>
    let B := maskedGridEdge l (l+1) q E D s t (8*√(s*t))⁻¹ f
    let J := if column then Bᵀ else B
    let H := gridEdge v l q (√u) g
    let V := Jᵀ * diagonal (fun i : SignedIndex l => haarSign i.1) * Hᵀ
    (Vᵀ*V).trace
  change F (k-m-1).toNat ≤ _
  rw [show (k-m-1).toNat = d+1 by dsimp [k]; omega]
  apply mix.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left pure (by positivity)) _) (sq_nonneg _)

end TimeFrequency.DyadicTriangularHilbert

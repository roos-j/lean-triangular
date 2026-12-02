module

public import Triangular.Auto.OffDiagonal.NativeChild
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

/-- Reorder the parent atoms into the selected child followed by its sibling. -/
def childSumEquiv (d : ℕ) (a : Bool) : SignedIndex d ⊕ SignedIndex d ≃ SignedIndex (d+1) :=
  Equiv.ofBijective (Sum.elim (childAtomEmbedding d a) (childAtomEmbedding d (!a))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl ((childAtomEmbedding d a).injective h)
      · have he : a = !a := congrArg Prod.fst h
        cases a <;> contradiction
      · have he : (!a) = a := congrArg Prod.fst h
        cases a <;> contradiction
      · exact congrArg Sum.inr ((childAtomEmbedding d (!a)).injective h)
    · simp [SignedIndex,pow_succ]; omega)

private theorem trace_reorder {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (X : Matrix ι ι ℝ) : (X.submatrix e e).trace = X.trace :=
  e.sum_comp (fun i => X i i)

/-- Relabeling the common range atoms preserves the mixed energy, even when
the two ranges carry noncommuting Gram matrices. -/
theorem mixedEnergy_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (δ : ℝ) (X Y : Matrix ι ι ℝ) :
    mixedEnergy δ (X.submatrix e e) (Y.submatrix e e) = mixedEnergy δ X Y := by
  have fc (f : ℝ → ℝ) (A : Matrix ι ι ℝ) :
      cfc f (A.submatrix e e) = (cfc f A).submatrix e e := cfc_reindex e.symm f A
  have H : 1-X.submatrix e e = (1-X).submatrix e e := by
    change _ = ((1 : Matrix ι ι ℝ).submatrix e e) - X.submatrix e e
    rw [submatrix_one_equiv]
  have S : Y.submatrix e e + δ • 1 = (Y+δ • 1).submatrix e e := by
    change _ = Y.submatrix e e + δ • ((1 : Matrix ι ι ℝ).submatrix e e)
    rw [submatrix_one_equiv]
  simp only [mixedEnergy,H,S,fc,submatrix_mul_equiv,trace_reorder]

/-- Double a parent edge on a half rectangle, then read its nonzero entries
in the child's own two atom bases. -/
def nativeHalfEdge (d : ℕ) (a b : Bool) (A : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ) :=
  (halfMultiplier (d+1) a * A * halfMultiplier (d+1) b).submatrix
    (childAtomEmbedding d a) (childAtomEmbedding d b)

theorem childRangeGram_reorder (d : ℕ) (a b : Bool)
    (A : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ) :
    let e := childSumEquiv d a
    let W := nativeHalfEdge d a b A
    (childRangeGram (d+1) a b A).submatrix e e =
      fromBlocks (W*Wᵀ) 0 0 (0 : Matrix (SignedIndex d) _ ℝ) := by
  intro e W
  let f := childSumEquiv d b
  let V := halfMultiplier (d+1) a * A * halfMultiplier (d+1) b
  have block : V.submatrix e f = fromBlocks W 0 0 (0 : Matrix (SignedIndex d) _ ℝ) := by
    ext (i|i) (j|j)
    · rfl
    all_goals
      simp [V,W,fromBlocks,Matrix.submatrix_apply,e,f,childSumEquiv,childAtomEmbedding,child_edge_apply]
  change (V*Vᵀ).submatrix e e = _
  rw [← submatrix_mul_equiv V Vᵀ e f e]
  change V.submatrix e f * (V.submatrix e f)ᵀ = _
  rw [block,fromBlocks_transpose,fromBlocks_multiply]
  simp

/-- A mixed child energy in the parent bases equals its native value. Both
Grams use the same central half, while their other halves may differ. -/
theorem mixedEnergy_child_eq_native (d : ℕ) (a b c : Bool) (δ : ℝ)
    (J L : Matrix (SignedIndex (d+1)) (SignedIndex (d+1)) ℝ) :
    let U := nativeHalfEdge d a b J
    let V := nativeHalfEdge d a c L
    mixedEnergy δ (childRangeGram (d+1) a b J) (childRangeGram (d+1) a c L) =
      mixedEnergy δ (U*Uᵀ) (V*Vᵀ) := by
  intro U V
  rw [← mixedEnergy_submatrix_equiv (childSumEquiv d a),childRangeGram_reorder,childRangeGram_reorder]
  exact mixedEnergy_zero_extension δ (by simpa using isHermitian_mul_conjTranspose_self U)
    (by simpa using isHermitian_mul_conjTranspose_self V)

end TimeFrequency.DyadicTriangularHilbert

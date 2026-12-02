module

public import Triangular.Auto.OffDiagonal.IntegratedCurvature
import Mathlib.Tactic

@[expose] public section

open Matrix Finset

namespace TimeFrequency.DyadicTriangularHilbert
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The middle edge, expressed in the domain Gram bases of the two incident edges. -/
def middleInGramBases (J L T : Matrix ι ι ℝ) :=
  (gramBasis L)ᵀ * T * gramBasis J

/-- Expand the cyclic trace in the same bases that occur in the entropy gap. -/
theorem trace_in_gram_bases (D J L T : Matrix ι ι ℝ) :
    (Jᵀ * D * L * T).trace =
      ∑ i, ∑ j, mixedGram D J L i j * middleInGramBases J L T j i := by
  have hp := (gramBasis_diagonalization J).1
  have hq := (gramBasis_diagonalization L).1
  change _ = (mixedGram D J L * middleInGramBases J L T).trace
  unfold mixedGram middleInGramBases
  rw [show (gramBasis J)ᵀ * (Jᵀ * D * L) * gramBasis L *
      ((gramBasis L)ᵀ * T * gramBasis J) =
      (gramBasis J)ᵀ * ((Jᵀ * D * L) * (gramBasis L * (gramBasis L)ᵀ) * T * gramBasis J) by
        simp only [Matrix.mul_assoc],hq,Matrix.mul_one,trace_mul_comm (gramBasis J)ᵀ]
  simp only [Matrix.mul_assoc,hp,Matrix.mul_one]

private theorem gram_weighted_columns (J L T : Matrix ι ι ℝ) :
    ∑ i, ∑ j, gramValues J i * (middleInGramBases J L T j i)^2 =
      ((T*Jᵀ)ᵀ*(T*Jᵀ)).trace := by
  let P := gramBasis J
  let Q := gramBasis L
  let N := middleInGramBases J L T
  have hq : Q * Qᵀ = 1 := (gramBasis_diagonalization L).1
  have hj : Jᵀ*J = P * diagonal (gramValues J) * Pᵀ := (gramBasis_diagonalization J).2.2
  calc
    _ = (diagonal (gramValues J) * (Nᵀ*N)).trace := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
      simp only [Matrix.mul_apply,
        Matrix.transpose_apply,Finset.mul_sum,N,sq]
    _ = (diagonal (gramValues J) * Pᵀ * Tᵀ * (Q*Qᵀ) * T * P).trace := by
      simp only [N,middleInGramBases,P,Q,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    _ = (P * diagonal (gramValues J) * Pᵀ * Tᵀ * T).trace := by
      rw [hq,Matrix.mul_one,trace_mul_comm _ P]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← hj,Matrix.transpose_mul,Matrix.transpose_transpose,trace_mul_comm _ (T*Jᵀ)]
      rw [show T * Jᵀ * (J * Tᵀ) = T * ((Jᵀ*J)*Tᵀ) by simp only [Matrix.mul_assoc],
        trace_mul_comm T]

private theorem gram_weighted_entries (J L T : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (gramValues J i + gramValues L j) * (middleInGramBases J L T j i)^2 =
      ((T*Jᵀ)ᵀ*(T*Jᵀ)).trace + ((Tᵀ*Lᵀ)ᵀ*(Tᵀ*Lᵀ)).trace := by
  simp only [add_mul,Finset.sum_add_distrib,gram_weighted_columns]
  congr 1
  rw [Finset.sum_comm, ← gram_weighted_columns L J Tᵀ]
  have h : (middleInGramBases J L T)ᵀ = middleInGramBases L J Tᵀ := by
    simp [middleInGramBases,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← h]
  rfl

/-- The part with at least one squared singular value greater than the cutoff. -/
def largeTrace (δ : ℝ) (D J L T : Matrix ι ι ℝ) : ℝ :=
  ∑ p ∈ (univ.filter fun p : ι × ι => δ < max (gramValues J p.1) (gramValues L p.2)),
    mixedGram D J L p.1 p.2 * middleInGramBases J L T p.2 p.1

/-- The complementary spectral band includes all ties at the cutoff. -/
def smallTrace (δ : ℝ) (D J L T : Matrix ι ι ℝ) : ℝ :=
  ∑ p ∈ (univ.filter fun p : ι × ι => max (gramValues J p.1) (gramValues L p.2) ≤ δ),
    mixedGram D J L p.1 p.2 * middleInGramBases J L T p.2 p.1

theorem trace_eq_large_add_small (δ : ℝ) (D J L T : Matrix ι ι ℝ) :
    (Jᵀ * D * L * T).trace = largeTrace δ D J L T + smallTrace δ D J L T := by
  rw [trace_in_gram_bases,← Fintype.sum_prod_type']
  simpa only [largeTrace,smallTrace,not_lt] using
    (sum_filter_add_sum_filter_not univ
      (fun p : ι × ι => δ < max (gramValues J p.1) (gramValues L p.2))
      (fun p => mixedGram D J L p.1 p.2 * middleInGramBases J L T p.2 p.1)).symm

/-- The large spectral band on one square is bounded by the entropy gap at its
central vertex and the squared mixed products at the other two vertices. -/
theorem largeTrace_sq_le (d : ℕ) (J L T : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (largeTrace δ D J L T)^2 ≤ 16 * rowGap d J L (entropyEnergy δ) *
      (((T*Jᵀ)ᵀ*(T*Jᵀ)).trace + ((Tᵀ*Lᵀ)ᵀ*(Tᵀ*Lᵀ)).trace) := by
  intro D
  let S := univ.filter fun p : SignedIndex d × SignedIndex d =>
    δ < max (gramValues J p.1) (gramValues L p.2)
  let W (p : SignedIndex d × SignedIndex d) := gramValues J p.1 + gramValues L p.2
  let M (p : SignedIndex d × SignedIndex d) := mixedGram D J L p.1 p.2
  let N (p : SignedIndex d × SignedIndex d) := middleInGramBases J L T p.2 p.1
  have hw p : 0 ≤ W p := add_nonneg (gramValues_nonneg ..) (gramValues_nonneg ..)
  have hp p : 0 < δ+W p := add_pos_of_pos_of_nonneg hδ (hw p)
  have hcs : (largeTrace δ D J L T)^2 ≤
      (∑ p ∈ S, (M p)^2 / (δ+W p)) * ∑ p ∈ S, (δ+W p)*(N p)^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun p _ => div_nonneg (sq_nonneg _) (hp p).le)
      (fun p _ => mul_nonneg (hp p).le (sq_nonneg _))
    intro p _
    change (M p * N p)^2 ≤ _
    apply le_of_eq
    field_simp [(hp p).ne']
  have hfirst : ∑ p ∈ S, (M p)^2 / (δ+W p) ≤ 8 * rowGap d J L (entropyEnergy δ) := by
    apply (sum_le_univ_sum_of_nonneg (fun p => div_nonneg (sq_nonneg _) (hp p).le)).trans
    have h := entropyEnergy_gap d J L hδ
    dsimp only at h
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8))
    rw [Fintype.sum_prod_type]
    simp only [M,W,D,add_assoc,_root_.mul_inv_rev,Finset.mul_sum,Finset.sum_div]
    apply le_of_eq
    congr 1 with i
    congr 1 with j
    ring
  have hsecond : ∑ p ∈ S, (δ+W p)*(N p)^2 ≤
      2 * (((T*Jᵀ)ᵀ*(T*Jᵀ)).trace + ((Tᵀ*Lᵀ)ᵀ*(Tᵀ*Lᵀ)).trace) := by
    rw [← gram_weighted_entries, ← Fintype.sum_prod_type']
    calc
      _ ≤ ∑ p ∈ S, 2 * (W p * (N p)^2) := by
        apply sum_le_sum
        intro p hs
        have hmax := (mem_filter.mp hs).2
        have hl : δ ≤ W p := le_trans (le_of_lt hmax) (max_le (le_add_of_nonneg_right
          (gramValues_nonneg ..)) (le_add_of_nonneg_left (gramValues_nonneg ..)))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ∑ p, 2 * (W p * (N p)^2) :=
        sum_le_univ_sum_of_nonneg fun p => by positivity [hw p]
      _ = _ := by rw [← mul_sum]
  exact hcs.trans ((mul_le_mul hfirst hsecond
    (sum_nonneg fun p _ => mul_nonneg (hp p).le (sq_nonneg _))
    ((sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (hp p).le).trans hfirst)).trans_eq (by ring))

def signMatrix (d : ℕ) := diagonal (fun i : SignedIndex d => haarSign i.1)

theorem signMatrix_orthogonal (d : ℕ) : (signMatrix d)ᵀ * signMatrix d = 1 := by
  rw [signMatrix,diagonal_transpose,diagonal_mul_diagonal,← Matrix.diagonal_one]
  apply congrArg diagonal
  funext i
  cases i.1 <;> norm_num [haarSign]

/-- Split the signed trace in the orientation of the local integral. -/
theorem signedTriangle_trace_split (d : ℕ) (A B C : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (δ : ℝ) :
    let D := signMatrix d
    (D*C*D*A*D*B).trace =
      largeTrace δ D Bᵀ C (D*A*D) + smallTrace δ D Bᵀ C (D*A*D) := by
  intro D
  rw [← trace_eq_large_add_small,Matrix.transpose_transpose,trace_mul_comm _ B]
  simp only [Matrix.mul_assoc]

/-- With the Haar isometries removed, the right side uses precisely the
two signed products controlled by mixed-energy extraction. -/
theorem signedTriangle_large_sq_le (d : ℕ) (A B C : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    let D := signMatrix d
    let X := A*D*B
    let Y := Aᵀ*D*Cᵀ
    (largeTrace δ D Bᵀ C (D*A*D))^2 ≤ 16 * rowGap d Bᵀ C (entropyEnergy δ) *
      ((Xᵀ*X).trace + (Yᵀ*Y).trace) := by
  intro D X Y
  have dt : Dᵀ = D := diagonal_transpose _
  have cancel (Z : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
      (D*Z)ᵀ*(D*Z) = Zᵀ*Z := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᵀ,signMatrix_orthogonal d,Matrix.one_mul]
  have h := largeTrace_sq_le d Bᵀ C (D*A*D) hδ
  simp only [Matrix.transpose_transpose] at h
  change _ ≤ 16 * rowGap d Bᵀ C (entropyEnergy δ) * _ at h
  rw [show D*A*D*B = D*X by simp only [X,Matrix.mul_assoc],
    show (D*A*D)ᵀ*Cᵀ = D*Y by simp only [Y,Matrix.transpose_mul,dt,Matrix.mul_assoc],
    cancel,cancel] at h
  exact h

/-- Sum the large-band estimate over squares with arbitrary nonnegative
weights and possibly different numbers of atoms on each square. -/
theorem sum_largeTrace_sq_le {α : Type*} (s : Finset α) (d : α → ℕ)
    (A B C : ∀ q, Matrix (SignedIndex (d q)) (SignedIndex (d q)) ℝ)
    (w : α → ℝ) (hw : ∀ q ∈ s, 0 ≤ w q) {δ : ℝ} (hδ : 0 < δ) :
    let D := fun q => signMatrix (d q)
    let X := fun q => A q * D q * B q
    let Y := fun q => (A q)ᵀ * D q * (C q)ᵀ
    (∑ q ∈ s, w q * |largeTrace δ (D q) (B q)ᵀ (C q) (D q*A q*D q)|)^2 ≤
      16 * (∑ q ∈ s, w q * rowGap (d q) (B q)ᵀ (C q) (entropyEnergy δ)) *
      ∑ q ∈ s, w q * (((X q)ᵀ*X q).trace + ((Y q)ᵀ*Y q).trace) := by
  intro D X Y
  rw [Finset.mul_sum s _ (16:ℝ)]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro q hq
    have h := entropyEnergy_gap (d q) (B q)ᵀ (C q) hδ
    have hg : 0 ≤ rowGap (d q) (B q)ᵀ (C q) (entropyEnergy δ) := by
      apply le_trans _ h
      apply div_nonneg _ (by norm_num)
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      positivity [gramValues_nonneg (B q)ᵀ i,gramValues_nonneg (C q) j]
    positivity [hw q hq]
  · intro q hq
    have nn (Z : Matrix (SignedIndex (d q)) (SignedIndex (d q)) ℝ) : 0 ≤ (Zᵀ*Z).trace := by
      simpa using (posSemidef_conjTranspose_mul_self Z).trace_nonneg
    positivity [hw q hq,nn (X q),nn (Y q)]
  · intro q _
    have h := signedTriangle_large_sq_le (d q) (A q) (B q) (C q) hδ
    dsimp only at h
    rw [mul_pow,sq_abs]
    convert! mul_le_mul_of_nonneg_left h (sq_nonneg (w q)) using 1; ring

end
end TimeFrequency.DyadicTriangularHilbert

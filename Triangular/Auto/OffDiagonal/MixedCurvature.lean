module

public import Triangular.Auto.OffDiagonal.ResolventGap
public import Triangular.Auto.OffDiagonal.SpectralQuadratic

@[expose] public section

open Matrix

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eigenvalues of the domain Gram, i.e. the squared singular values including zeros. -/
noncomputable def gramValues (J : Matrix ι ι ℝ) := (isHermitian_conjTranspose_mul_self J).eigenvalues

/-- Orthonormal basis of right singular vectors, as columns. -/
noncomputable def gramBasis (J : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (isHermitian_conjTranspose_mul_self J).eigenvectorUnitary

theorem gramValues_nonneg (J : Matrix ι ι ℝ) (i : ι) : 0 ≤ gramValues J i :=
  (posSemidef_conjTranspose_mul_self J).eigenvalues_nonneg i

theorem gramBasis_diagonalization (J : Matrix ι ι ℝ) :
    gramBasis J * (gramBasis J)ᵀ = 1 ∧ (gramBasis J)ᵀ * gramBasis J = 1 ∧
    Jᵀ * J = gramBasis J * diagonal (gramValues J) * (gramBasis J)ᵀ := by
  let u := (isHermitian_conjTranspose_mul_self J).eigenvectorUnitary
  have htr : (gramBasis J)ᵀ = star (u : Matrix ι ι ℝ) :=
    (conjTranspose_eq_transpose_of_trivial _).symm
  rw [htr]
  refine ⟨Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u, ?_⟩
  simpa only [gramBasis, gramValues, Unitary.conjStarAlgAut_apply,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp, u] using
    (isHermitian_conjTranspose_mul_self J).spectral_theorem

/-- Signed mixed Gram entries in the two right singular bases. -/
noncomputable def mixedGram (D J L : Matrix ι ι ℝ) :=
  (gramBasis J)ᵀ * (Jᵀ * D * L) * gramBasis L

noncomputable def rowEnergy (f : ℝ → ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Matrix ι κ ℝ) := (cfc f (Rᵀ * R)).trace

noncomputable def rowGap (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) (f : ℝ → ℝ) :=
  (rowEnergy f (childRow d false false J L) + rowEnergy f (childRow d false true J L) +
    rowEnergy f (childRow d true false J L) + rowEnergy f (childRow d true true J L)) / 4 -
    rowEnergy f (fromCols J L)

/-- The resolvent gap detects every entry of the off-diagonal block in the
singular bases, with one resolvent denominator from each incident edge. -/
theorem logRemainder_gap_mixed (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (h : ℝ) (hh : 0 < h) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    (∑ i, ∑ j, (mixedGram D J L i j)^2 / ((h+4*gramValues J i)*(h+4*gramValues L j))) / 2 ≤
      rowGap d J L (logRemainder h) := by
  intro D
  let P := gramBasis J
  let Q := gramBasis L
  let E := fromBlocks P 0 0 Q
  let z := Sum.elim (gramValues J) (gramValues L)
  let w := fun i => (h + 4 * z i)⁻¹
  let R := fromCols J L
  let U := Rᵀ * D * R
  obtain ⟨p₁,p₂,p₃⟩ := gramBasis_diagonalization J
  obtain ⟨q₁,q₂,q₃⟩ := gramBasis_diagonalization L
  have hW := inv_add_smul_of_diagonalization (E := E) (z := z)
    (by simp [E,P,Q,fromBlocks_transpose,fromBlocks_multiply,p₁,q₁])
    (by simp [E,P,Q,fromBlocks_transpose,fromBlocks_multiply,p₂,q₂])
    (A := fromBlocks (Jᵀ * J) 0 0 (Lᵀ * L)) (by
      rw [p₃, q₃]
      simp [E, z, P, Q, ← fromBlocks_diagonal, fromBlocks_transpose, fromBlocks_multiply])
    h 4 (fun i => by
      cases i with
      | inl i => exact ne_of_gt (by dsimp [z]; linarith [gramValues_nonneg J i])
      | inr i => exact ne_of_gt (by dsimp [z]; linarith [gramValues_nonneg L i]))
  have hw (i) : 0 ≤ w i := by
    cases i with
    | inl i => exact inv_nonneg.mpr (by dsimp [z]; linarith [gramValues_nonneg J i])
    | inr i => exact inv_nonneg.mpr (by dsimp [z]; linarith [gramValues_nonneg L i])
  have hsymm : Uᵀ = U := by simp [U,D,transpose_mul,Matrix.mul_assoc]
  have bound := mixed_block_le_quadratic_trace w hw E U hsymm
  have ent (i j : SignedIndex d) : (Eᵀ * U * E) (.inl i) (.inr j) = mixedGram D J L i j := by
    simp [U, R, E, P, Q, mixedGram, fromBlocks_transpose, transpose_fromCols, fromRows_mul,
      fromBlocks_multiply]
  apply le_trans _ (childRow_logRemainder_gap d J L hh)
  rw [hW]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ bound
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ent]
  simp [w, z, div_eq_mul_inv]
  ring

end TimeFrequency.DyadicTriangularHilbert

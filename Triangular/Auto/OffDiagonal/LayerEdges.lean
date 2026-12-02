module

public import Triangular.Auto.OffDiagonal.TerminalMass
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Probability-normalized matrix of a function on the common fine grid.
Indices follow the order of the two physical coordinates in the input plane. -/
def gridEdge (v : Fin 3) (d : ℕ) (q : Tile) (a : ℝ) (f : ℕ × ℕ → ℝ) :
    Matrix (SignedIndex d) (SignedIndex d) ℝ :=
  fun i j => (((2:ℝ)^(d+1))⁻¹*a)*f (projectedAtomPair v d q i j)

/-- The first edge with its probability weight at depth d and its mask taken
at depth e. Taking e=d+2 evaluates a child using the parent's mask. -/
def maskedGridEdge (d e : ℕ) (q : Tile) (E : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (s t a : ℝ) (f : ℕ × ℕ → ℝ) :=
  gridEdge 0 d q a fun p => if p ∈ retainedSquares E D e s t then f p else 0

theorem gridEdge_abs_bound (v d q) (a : ℝ) (ha : 0 ≤ a) (E : Finset (ℕ × ℕ))
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) (i j) :
    |gridEdge v d q a f i j| ≤ if projectedAtomPair v d q i j ∈ E then ((2:ℝ)^(d+1))⁻¹*a else 0 := by
  rw [gridEdge,abs_mul,abs_of_nonneg (show 0 ≤ ((2:ℝ)^(d+1))⁻¹*a by positivity)]
  simpa [mul_ite] using mul_le_mul_of_nonneg_left (hf (projectedAtomPair v d q i j))
    (show 0 ≤ ((2:ℝ)^(d+1))⁻¹*a by positivity)

theorem maskedGridEdge_eq_projections (d : ℕ) (q : Tile) (E D) (s t a : ℝ)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    let rows := retainedFibers (E.image Prod.swap) D d q.second q.third t
    let cols := retainedFibers E D d q.third q.second s
    maskedGridEdge d (d+1) q E D s t a f =
      (((2:ℝ)^(d+1))⁻¹*a) • (maskProjection rows *
        (Matrix.of fun i j => f (projectedAtomPair 0 d q i j)) * maskProjection cols) := by
  intro rows cols
  ext i j
  rw [Matrix.smul_apply,maskProjection_apply]
  let p := projectedAtomPair 0 d q i j
  have equiv : p ∈ retainedSquares E D (d+1) s t ↔ p ∈ E ∧ i ∈ rows ∧ j ∈ cols :=
    mem_retainedSquares_on E D d q.second q.third i j s t
  change _ * (if p ∈ retainedSquares E D (d+1) s t then f p else 0) =
    _ * (if i ∈ rows ∧ j ∈ cols then f p else 0)
  simp only [equiv]
  by_cases he : p ∈ E
  · simp [he]
  · have h := hf p
    simp [he] at h
    simp [he,h]

theorem maskedGridEdge_norm_le (d : ℕ) (q : Tile) (E D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : d+1 ∈ D) (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    ‖maskedGridEdge d (d+1) q E D s t (8*√(s*t))⁻¹ f‖ ≤ 1/8 := by
  rw [maskedGridEdge_eq_projections _ _ _ _ _ _ _ _ hf]
  exact masked_edge_opNorm E D d q.second q.third hs ht hd _ (fun i j => hf _)

theorem gridEdge_gram_mass_le (m : ℤ) (d : ℕ) (v : Fin 3) (T : Finset Tile)
    (E : Finset (ℕ × ℕ)) (a : ℝ) (ha : 0 ≤ a) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    let J := fun q => gridEdge v d q a f
    squareArea (m+d+1) * ∑ q ∈ T, (J q * (J q)ᵀ).trace ≤ a^2*(squareArea m*E.card) :=
  terminal_gram_mass_le m d v T E _ a (fun q _ => gridEdge_abs_bound v d q a ha E f hf)

/-- At every terminal level the scaled, masked first edge has total squared
Hilbert–Schmidt mass at most a² times the smallest support area. -/
theorem maskedGridEdge_gram_mass_le (m : ℤ) (d e : ℕ) (T : Finset Tile)
    (E D) (s t a : ℝ) (ha : 0 ≤ a) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    let J := fun q => maskedGridEdge d e q E D s t a f
    squareArea (m+d+1) * ∑ q ∈ T, (J q * (J q)ᵀ).trace ≤ a^2*(squareArea m*E.card) := by
  apply gridEdge_gram_mass_le _ _ _ _ _ _ ha
  intro p
  split
  · exact hf p
  · split <;> norm_num

/-- The support hypothesis of the two-threshold estimate pays for either
ancillary edge, including the input whose edge matrix is transposed. -/
theorem layerEdge_gram_mass_le (m : ℤ) (d : ℕ) (v : Fin 3) (T : Finset Tile)
    (E G : Finset (ℕ × ℕ)) {s : ℝ} (hs : 0 ≤ s) (hG : s*G.card ≤ 2*E.card)
    (g : ℕ × ℕ → ℝ) (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0) :
    let J := fun q => gridEdge v d q (√s) g
    squareArea (m+d+1) * ∑ q ∈ T, (J q * (J q)ᵀ).trace ≤ 2*(squareArea m*E.card) := by
  intro J
  apply (gridEdge_gram_mass_le m d v T G (√s) (Real.sqrt_nonneg _) g hg).trans
  rw [Real.sq_sqrt hs]
  have h := mul_le_mul_of_nonneg_left hG (show 0 ≤ squareArea m by unfold squareArea; positivity)
  linarith only [h]

end TimeFrequency.DyadicTriangularHilbert

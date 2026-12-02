module

public import Triangular.Auto.OffDiagonal.CentralEnergy
public import Triangular.Auto.OffDiagonal.SpectralTrace
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem forestSum_eq_sum_sigma (K : ℤ) (roots : Finset Tile) (N : ℕ) (F : ℤ → Tile → ℝ) :
    forestSum K roots N F = ∑ z ∈ (range N).sigma (descendants roots),
      squareArea (K-z.1)*F (K-z.1) z.2 := by
  simp only [forestSum,sum_sigma,mul_sum]

def layerLargeTrace (m : ℤ) (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (s t : ℝ)
    (f g h : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  let a := maskedGridEdge d (d+1) q E D s t (8*√(s*t))⁻¹ f
  let b := gridEdge 1 d q (√s) g
  let c := gridEdge 2 d q (√t) h
  |largeTrace (s*t) (signMatrix d) b c (signMatrix d*a*signMatrix d)|

/-- The high-singular-value part of the triangular trace on the two density
layers, summed over an arbitrary finite forest of admissible triples. -/
theorem forest_largeTrace_le (m : ℤ) (b N : ℕ) (roots : Finset Tile)
    (E G H : Finset (ℕ × ℕ)) (D : Finset ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (hG : s*G.card ≤ 2*E.card) (hH : t*H.card ≤ 2*E.card) (f g h : ℕ × ℕ → ℝ)
    (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0)
    (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0) :
    let K := m + (b+N:ℕ) + 1
    forestSum K roots N (layerLargeTrace m E D s t f g h) ≤
      256*(Real.log (2/(s*t)))^2*(squareArea m*E.card) := by
  intro K
  let T := (range N).sigma (descendants roots)
  let level := fun z : Σ _ : ℕ, Tile => K-z.1
  let d := fun z => (level z-m-1).toNat
  let A := fun z => maskedGridEdge (d z) (d z+1) z.2 E D s t (8*√(s*t))⁻¹ f
  let B := fun z => (gridEdge 1 (d z) z.2 (√s) g)ᵀ
  let C := fun z => gridEdge 2 (d z) z.2 (√t) h
  let w := fun z => squareArea (level z)
  let δ := s*t
  let M := squareArea m*E.card
  let L := Real.log (2/δ)
  have hδ : 0 < δ := mul_pos hs ht
  have hpos : 0 ≤ M := by unfold M squareArea; positivity
  have hu : δ ≤ 1 := (mul_le_mul hs' ht' ht.le zero_le_one).trans_eq (one_mul _)
  have hx : 2 ≤ 2/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have logs : Real.log (1+2/δ) ≤ 2*L := by
    calc
      _ ≤ Real.log ((2/δ)^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (2/δ-2)])
      _ = _ := by simp [L,Real.log_pow]
  have cs := sum_largeTrace_sq_le T d A B C w (fun z _ => by dsimp [w,squareArea]; positivity) hδ
  let R := centralRowGap m (√s) (√t) g h (entropyEnergy δ)
  let X := signedMixedMass m true E D s t f g
  let Y := signedMixedMass m false E D s t f h
  let Z := layerLargeTrace m E D s t f g h
  have cs' : (forestSum K roots N Z)^2 ≤
      16 * forestSum K roots N R * (forestSum K roots N X + forestSum K roots N Y) := by
    simp only [forestSum_eq_sum_sigma]
    dsimp only at cs
    simpa only [T,d,level,w,Z,layerLargeTrace,A,B,C,X,Y,R,centralRowGap,signedMixedMass,
      Matrix.transpose_transpose,Bool.false_eq_true,↓reduceIte,signMatrix,mul_add,sum_add_distrib] using cs
  have hi := forest_central_entropy_le m b N roots E G H hs ht hs' ht' hG hH g h hg hh
  have hX := forest_signedMixedMass_le_log_cube m b N roots true E G D hs ht hs' ht' hD hG f g hf hg
  have hY := forest_signedMixedMass_le_log_cube m b N roots false E H D hs ht hs' ht' hD hH f h hf hh
  change forestSum K roots N R ≤ 4*Real.log (1+2/δ)*M at hi
  change forestSum K roots N X ≤ 250*L^3*M at hX
  change forestSum K roots N Y ≤ 250*L^3*M at hY
  have nn (col : Bool) (u : ℕ × ℕ → ℝ) : 0 ≤ forestSum K roots N (signedMixedMass m col E D s t f u) := by
    refine sum_nonneg fun i _ => mul_nonneg (by unfold squareArea; positivity) (sum_nonneg fun q _ => ?_)
    have gram {ι : Type} [Fintype ι] (W : Matrix ι ι ℝ) : 0 ≤ (Wᵀ*W).trace := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (posSemidef_conjTranspose_mul_self W).trace_nonneg
    exact gram _
  have bound : (forestSum K roots N Z)^2 ≤ (256*L^2*M)^2 := by
    apply cs'.trans
    calc
      _ ≤ (16*(8*L*M))*(500*L^3*M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hi.trans (by
          apply mul_le_mul_of_nonneg_right _ hpos; linarith)) (by norm_num))
          (by linarith only [hX,hY]) (add_nonneg (nn true g) (nn false h)) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hL 4) (sq_nonneg M)]
  exact le_of_sq_le_sq bound (by positivity)

end TimeFrequency.DyadicTriangularHilbert

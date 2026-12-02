module

public import Triangular.Auto.OffDiagonal.RowStarTerminal
public import Triangular.Auto.OffDiagonal.ForestMixedMass
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Energy of the two ancillary edges at their common vertex. These edges
carry their original support at every depth. -/
def centralEnergy (m : ℤ) (s t : ℝ) (g h : ℕ × ℕ → ℝ) (f : ℝ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  rowEnergy f (fromCols (gridEdge 1 d q s g) (gridEdge 2 d q t h))

def centralRowGap (m : ℤ) (s t : ℝ) (g h : ℕ × ℕ → ℝ) (f : ℝ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  rowGap d (gridEdge 1 d q s g) (gridEdge 2 d q t h) f

theorem centralEnergy_at (m : ℤ) (d : ℕ) (q : Tile) (s t : ℝ) (g h : ℕ × ℕ → ℝ) (f : ℝ → ℝ) :
    centralEnergy m s t g h f (m+d+1) q = rowEnergy f (fromCols (gridEdge 1 d q s g) (gridEdge 2 d q t h)) :=
  congrArg (fun l => rowEnergy f (fromCols (gridEdge 1 l q s g) (gridEdge 2 l q t h)))
    (show (m+(d:ℤ)+1-m-1).toNat = d by omega)

theorem centralRowGap_eq (m : ℤ) (d : ℕ) (q : Tile) (s t : ℝ) (g h : ℕ × ℕ → ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    let k := m + (d+1:ℕ) + 1
    let energy := centralEnergy m s t g h f
    centralRowGap m s t g h f k q =
      (∑ z : Bool × Bool, energy (m+d+1) (q.child z.1 z.2))/4 - energy k q := by
  intro k energy
  let J := gridEdge 1 (d+1) q s g
  let L := gridEdge 2 (d+1) q t h
  have point a b : rowEnergy f (childRow (d+1) a b J L) =
      energy (m+d+1) (q.child a (xor a b)) := by
    have j := gridEdge_child 1 d q a (xor a b) s g
    have l := gridEdge_child 2 d q a (xor a b) t h
    change _ = nativeHalfEdge d _ _ _ at j l
    dsimp only [energy]
    rw [childRow_energy_eq_native _ _ _ _ _ f hf,centralEnergy_at]
    cases a <;> cases b <;> exact congrArg₂ (fun A B => rowEnergy f (fromCols A B)) j.symm l.symm
  have eq : centralRowGap m s t g h f k q = rowGap (d+1) J L f :=
    congrArg (fun l => rowGap l (gridEdge 1 l q s g) (gridEdge 2 l q t h) f)
      (show (k-m-1).toNat = d+1 by dsimp [k]; omega)
  rw [eq,show energy k q = _ from centralEnergy_at m (d+1) q s t g h f]
  simp [rowGap,point,Fintype.sum_prod_type,J,L,Bool.xor]
  ring

/-- Exact telescoping of the central star with no child-mask correction. -/
theorem centralRowGap_sum (m : ℤ) (b N : ℕ) (roots : Finset Tile) (s t : ℝ)
    (g h : ℕ × ℕ → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    let K := m + (b+N:ℕ) + 1
    let en := centralEnergy m s t g h f
    forestSum K roots N (centralRowGap m s t g h f) =
      squareArea (m+b+1)*(∑ q ∈ descendants roots N, en (m+b+1) q) -
      squareArea K*(∑ q ∈ roots, en K q) := by
  intro K en
  have tel := telescope_energy K roots N en en
  simp only [sub_self,sum_const_zero,add_zero,Nat.cast_zero,sub_zero,descendants] at tel
  rw [show K-(N:ℤ) = m+b+1 by dsimp [K]; omega] at tel
  rw [← tel]
  refine sum_congr rfl fun i hi => congrArg _ (sum_congr rfl fun q _ => ?_)
  let d := b+(N-(i+1))
  have hn := mem_range.mp hi
  rw [show K-(i:ℤ)-1 = m+d+1 by dsimp [K,d]; omega]
  rw [show K-(i:ℤ) = m + (d+1:ℕ) + 1 by dsimp [K,d]; omega]
  exact centralRowGap_eq m d q s t g h f hf

/-- The entropy-energy sum used for the large singular values of the
triangular trace. The hypotheses bound both normalized support areas. -/
theorem forest_central_entropy_le (m : ℤ) (b N : ℕ) (roots : Finset Tile) (E G H : Finset (ℕ × ℕ))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hG : s*G.card ≤ 2*E.card) (hH : t*H.card ≤ 2*E.card)
    (g h : ℕ × ℕ → ℝ) (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0)
    (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0) :
    let K := m + (b+N:ℕ) + 1
    forestSum K roots N (centralRowGap m (√s) (√t) g h (entropyEnergy (s*t))) ≤
      4*Real.log (1+2/(s*t))*(squareArea m*E.card) := by
  intro K
  let f := entropyEnergy (s*t)
  let en := centralEnergy m (√s) (√t) g h f
  let A := squareArea (m+b+1)
  let M := squareArea m*E.card
  let c := Real.log (1+2/(s*t))
  have pos := mul_pos hs ht
  have root q (_ : q ∈ roots) : 0 ≤ en K q := by
    dsimp only [en,K]
    rw [centralEnergy_at]
    let R := fromCols (gridEdge 1 (b+N) q (√s) g) (gridEdge 2 (b+N) q (√t) h)
    have ps : (Rᵀ*R).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self R
    change 0 ≤ (cfc f (Rᵀ*R)).trace
    rw [ps.1.trace_cfc]
    exact sum_nonneg fun i _ => (entropyEnergy_bounds pos (ps.eigenvalues_nonneg i)).1
  let J := fun q => gridEdge 1 b q (√s) g
  let L := fun q => gridEdge 2 b q (√t) h
  have point q : en (m+b+1) q ≤ c*((J q*(J q)ᵀ).trace + (L q*(L q)ᵀ).trace) := by
    dsimp only [en]
    rw [centralEnergy_at]
    apply rowStar_entropy_terminal _ _ pos
    · exact (gridEdge_norm_le _ _ _ (Real.sqrt_nonneg _) _ (fun p => (hg p).trans (by split <;> norm_num))).trans
        ((Real.sqrt_le_iff).mpr ⟨zero_le_one,by simpa using hs'⟩)
    · exact (gridEdge_norm_le _ _ _ (Real.sqrt_nonneg _) _ (fun p => (hh p).trans (by split <;> norm_num))).trans
        ((Real.sqrt_le_iff).mpr ⟨zero_le_one,by simpa using ht'⟩)
  rw [centralRowGap_sum _ _ _ _ _ _ _ _ _ (entropyEnergy_zero _)]
  apply (sub_le_self _ (mul_nonneg (by unfold squareArea; positivity) (sum_nonneg root))).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => point q) (by dsimp [A,squareArea]; positivity)).trans
  rw [← mul_sum,sum_add_distrib]
  have mass := add_le_add (layerEdge_gram_mass_le m b 1 (descendants roots N) E G hs.le hG g hg)
    (layerEdge_gram_mass_le m b 2 (descendants roots N) E H ht.le hH h hh)
  have hc : 0 ≤ c := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have total := mul_le_mul_of_nonneg_left mass hc
  dsimp only [J,L,c] at *
  linarith only [total]

end TimeFrequency.DyadicTriangularHilbert

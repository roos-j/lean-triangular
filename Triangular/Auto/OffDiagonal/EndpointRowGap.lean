module

public import Triangular.Auto.OffDiagonal.SmallStarLoss
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

def endpointEnergy (m : ℤ) (col : Bool) (offset : ℕ) (E : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (s t a r : ℝ) (f g : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  endpointStar col (maskedGridEdge d (d+1+offset) q E D s t a f)
    (gridEdge (if col then 1 else 2) d q r g)

def endpointRowGap (m : ℤ) (col : Bool) (E : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (s t a r : ℝ) (f g : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  let A := maskedGridEdge d (d+1) q E D s t a f
  rowGap d (if col then Aᵀ else A) (gridEdge (if col then 1 else 2) d q r g)ᵀ smallEnergy

theorem endpointEnergy_at (m : ℤ) (d : ℕ) (col : Bool) (offset : ℕ) (q : Tile)
    (E D) (s t a r : ℝ) (f g : ℕ × ℕ → ℝ) :
    endpointEnergy m col offset E D s t a r f g (m+d+1) q =
      endpointStar col (maskedGridEdge d (d+1+offset) q E D s t a f)
        (gridEdge (if col then 1 else 2) d q r g) :=
  congrArg (fun l => endpointStar col (maskedGridEdge l (l+1+offset) q E D s t a f)
    (gridEdge (if col then 1 else 2) l q r g)) (show (m+(d:ℤ)+1-m-1).toNat = d by omega)

theorem endpointRowGap_eq (m : ℤ) (d : ℕ) (col : Bool) (q : Tile) (E D)
    (s t a r : ℝ) (f g : ℕ × ℕ → ℝ) :
    let k := m+(d+1:ℕ)+1
    let en := fun o => endpointEnergy m col o E D s t a r f g
    endpointRowGap m col E D s t a r f g k q =
      (∑ z : Bool × Bool, en 1 (m+d+1) (q.child z.1 z.2))/4-en 0 k q := by
  intro k en
  let A := maskedGridEdge (d+1) (d+2) q E D s t a f
  let J := if col then Aᵀ else A
  let G := gridEdge (if col then 1 else 2) (d+1) q r g
  have egap : endpointRowGap m col E D s t a r f g k q = rowGap (d+1) J Gᵀ smallEnergy :=
    congrArg (fun l =>
      let H := maskedGridEdge l (l+1) q E D s t a f
      rowGap l (if col then Hᵀ else H) (gridEdge (if col then 1 else 2) l q r g)ᵀ smallEnergy)
      (show (k-m-1).toNat = d+1 by dsimp [k]; omega)
  have point u v : rowEnergy smallEnergy (childRow (d+1) u v J Gᵀ) =
      en 1 (m+d+1) (q.child (xor u v) (if col then v else u)) := by
    let y := if col then v else u
    have hA := gridEdge_child 0 d q (xor u v) y a
      (fun p => if p ∈ retainedSquares E D (d+2) s t then f p else 0)
    have hG := gridEdge_child (if col then 1 else 2) d q (xor u v) y r g
    change _ = nativeHalfEdge d _ _ _ at hA hG
    dsimp only [en]
    rw [endpointEnergy_at,childRow_energy_eq_native _ _ _ _ _ smallEnergy smallEnergy_zero,nativeHalfEdge_transpose]
    cases col
    · cases u <;> cases v <;> exact congrArg₂ (fun H V => rowEnergy smallEnergy (fromCols H Vᵀ)) hA.symm hG.symm
    · cases u <;> cases v <;> simp only [J,↓reduceIte,nativeHalfEdge_transpose] <;>
        exact congrArg₂ (fun H V => rowEnergy smallEnergy (fromCols Hᵀ Vᵀ)) hA.symm hG.symm
  rw [egap,show en 0 k q = rowEnergy smallEnergy (fromCols J Gᵀ) from endpointEnergy_at ..]
  simp only [rowGap,point,Fintype.sum_prod_type,Fintype.sum_bool]
  cases col <;> simp <;> ring

theorem endpointRowGap_sum_eq (m : ℤ) (b N : ℕ) (roots : Finset Tile) (col : Bool)
    (E D) (s t a r : ℝ) (f g : ℕ × ℕ → ℝ) :
    let K := m+(b+N:ℕ)+1
    let en := fun o => endpointEnergy m col o E D s t a r f g
    forestSum K roots N (endpointRowGap m col E D s t a r f g) = forestGap K roots N (en 0) (en 1) := by
  intro K en
  refine sum_congr rfl fun i hi => congrArg _ (sum_congr rfl fun q _ => ?_)
  let d := b+(N-(i+1))
  have := mem_range.mp hi
  rw [show K-(i:ℤ)-1 = m+d+1 by dsimp [K,d]; omega,show K-(i:ℤ) = m+(d+1:ℕ)+1 by dsimp [K,d]; omega]
  exact endpointRowGap_eq ..

private theorem endpointStar_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (col : Bool) (A G : Matrix ι ι ℝ) :
    0 ≤ endpointStar col A G := small_rowEnergy_nonneg (fromCols (if col then Aᵀ else A) Gᵀ)

private theorem endpointStar_terminal {ι : Type*} [Fintype ι] [DecidableEq ι] (col : Bool) (A G : Matrix ι ι ℝ) :
    endpointStar col A G ≤ 2*((A*Aᵀ).trace+(G*Gᵀ).trace) := by
  have gram (W : Matrix ι ι ℝ) : (Wᵀ*Wᵀᵀ).trace = (W*Wᵀ).trace := by rw [transpose_transpose,trace_mul_comm]
  cases col
  · simpa only [endpointStar,Bool.false_eq_true,↓reduceIte,gram] using rowStar_small_terminal A Gᵀ
  · simpa only [endpointStar,Bool.false_eq_true,↓reduceIte,gram] using rowStar_small_terminal Aᵀ Gᵀ

theorem forest_endpointRowGap_le (m : ℤ) (b N : ℕ) (roots : Finset Tile) (col : Bool)
    (E G : Finset (ℕ × ℕ)) (D : Finset ℕ) (s t a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0)
    (hdens : ∀ p, g p ≠ 0 → fiberDensity (if col then E else E.image Prod.swap) D p ≤
      (if col then s else t)) :
    let K := m+(b+N:ℕ)+1
    forestSum K roots N (endpointRowGap m col E D s t a r f g) ≤
      4*a^2*(squareArea m*E.card) + 2*r^2*(squareArea m*G.card) := by
  intro K
  let en := fun o => endpointEnergy m col o E D s t a r f g
  let d := fun n => b+(N-n)
  let R := fun e => retainedSquares E D (e+1) s t
  have root q (_ : q ∈ roots) : 0 ≤ en 0 K q := by
    dsimp only [en,K]; rw [endpointEnergy_at]; exact endpointStar_nonneg .. 
  have loss n (hn : n < N) (q : Tile) (_ : q ∈ descendants roots (n+1)) :
      en 1 (K-(n+1:ℕ)) q - en 0 (K-(n+1:ℕ)) q ≤
        (2*a^2)*((localSupportAtoms 0 (d (n+1)) q (R (d n) \ R (d (n+1)))).card *
          (((2:ℝ)^(d (n+1)+1))⁻¹)^2) := by
    have dt : d n + 1 = d (n+1)+2 := by dsimp [d]; omega
    have hk : K-(n+1:ℕ) = m+d (n+1)+1 := by dsimp [K,d]; omega
    dsimp only [en]
    rw [hk,endpointEnergy_at,endpointEnergy_at]
    simpa only [R,dt,Nat.add_zero] using native_smallStar_loss (d (n+1)) q col E D s t a r ha f g
      (fun p => (hf p).trans (by split <;> norm_num)) hdens
  have H := forestGap_le_terminal_add_support m b N roots E R
    (fun i j h => retainedSquares_mono E D s t (Nat.add_le_add_right h 1))
    (filter_subset ..) (show 0 ≤ 2*a^2 by positivity) (en 0) (en 1)
  simp only [Nat.sub_zero] at H
  specialize H root loss
  let T := descendants roots N
  let J := fun q => maskedGridEdge b (b+1) q E D s t a f
  let V := fun q => gridEdge (if col then 1 else 2) b q r g
  have point q : en 0 (m+b+1) q ≤ 2*(((J q)*(J q)ᵀ).trace+((V q)*(V q)ᵀ).trace) := by
    dsimp only [en]; rw [endpointEnergy_at]
    exact endpointStar_terminal col (J q) (V q)
  have terminal := mul_le_mul_of_nonneg_left (sum_le_sum (s := T) fun q _ => point q)
    (show 0 ≤ squareArea (m+b+1) by unfold squareArea; positivity)
  rw [← mul_sum,sum_add_distrib] at terminal
  have mJ := maskedGridEdge_gram_mass_le m b (b+1) T E D s t a ha f hf
  have mV := gridEdge_gram_mass_le m b (if col then 1 else 2) T G r hr g hg
  change forestGap K roots N (en 0) (en 1) ≤ squareArea (K-N) * (∑ q ∈ T, en 0 (K-N) q) +
    (2*a^2)*(squareArea m*E.card) at H
  rw [show K-(N:ℤ) = m+b+1 by dsimp [K]; omega] at H
  rw [endpointRowGap_sum_eq]
  dsimp only at mJ mV
  change squareArea (m+b+1) * (∑ q ∈ T, (J q*(J q)ᵀ).trace) ≤ _ at mJ
  change squareArea (m+b+1) * (∑ q ∈ T, (V q*(V q)ᵀ).trace) ≤ _ at mV
  apply H.trans
  linarith only [terminal,mJ,mV]

end TimeFrequency.DyadicTriangularHilbert

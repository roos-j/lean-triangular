module

public import Triangular.Auto.OffDiagonal.PhysicalGap
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- Sum of a local quantity over the nonterminal levels of a finite forest,
with the physical area of each square as its weight. -/
def forestSum (K : ℤ) (roots : Finset Tile) (N : ℕ) (F : ℤ → Tile → ℝ) :=
  ∑ n ∈ range N, squareArea (K-n)* ∑ q ∈ descendants roots n, F (K-n) q

/-- Extracted Hilbert–Schmidt mass at either endpoint of the masked
edge. The Taylor cutoff is free and the bound has no forest-size factor. -/
theorem forest_signedMixedMass_le (m : ℤ) (b N n : ℕ) (roots : Finset Tile) (column : Bool)
    (E G₀ : Finset (ℕ × ℕ)) (D : Finset ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (hG : (if column then s else t)*G₀.card ≤ 2*E.card)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G₀ then 1 else 0) :
    let K := m + (b+N:ℕ) + 1
    let gain := (8*√(s*t))⁻¹
    forestSum K roots N (signedMixedMass m column E D s t f g) ≤
      ((n:ℝ)+1)^2*(2*(2*Real.log (1+1/(s*t))+41/32) + 24*((1/16:ℝ)^n)^2*gain^2) *
        (squareArea m * E.card) := by
  intro K gain
  let P := fun o => layerQuarticEnergy m o E D s t f
  let Q := fun o => layerMixedEnergy m column o E D s t f g
  let F := signedMixedMass m column E D s t f g
  let gap := fun (e : ℕ → ℤ → Tile → ℝ) (k : ℤ) (q : Tile) =>
    (∑ b : Bool × Bool, e 1 (k-1) (q.child b.1 b.2))/4 - e 0 k q
  let C := ((n:ℝ)+1)^2
  let B := 8*((1/16:ℝ)^n)^2
  let M := squareArea m * E.card
  have hC : 0 ≤ C := sq_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have point (i : ℕ) (hi : i ∈ range N) (q : Tile) : F (K-i) q ≤
      C*(2*gap Q (K-i) q + B*gap P (K-i) q) := by
    let l := b+(N-(i+1))
    have hn := mem_range.mp hi
    have k : K-(i:ℤ) = m + (l+1:ℕ) + 1 := by dsimp [K,l]; omega
    have low : K-(i:ℤ)-1 = m + l + 1 := by dsimp [K,l]; omega
    dsimp only [gap]
    rw [low,k]
    exact signedMixedMass_le_gaps m l n q column E D hs ht hs' ht'
      (hD _ (by dsimp [l]; omega) (by dsimp [l]; omega)) f g hf
      (fun p => (hg p).trans (by split <;> norm_num))
  have localSum i (hi : i ∈ range N) :
      squareArea (K-i)*∑ q ∈ descendants roots i, F (K-i) q ≤
      C*(2*(squareArea (K-i)*∑ q ∈ descendants roots i, gap Q (K-i) q) +
        B*(squareArea (K-i)*∑ q ∈ descendants roots i, gap P (K-i) q)) := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => point i hi q)
      (show 0 ≤ squareArea (K-i) by unfold squareArea; positivity)).trans_eq
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
    ring
  have full := sum_le_sum localSum
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at full
  have mixed := forest_mixed_energy_le m b N roots column E G₀ D hs ht hs' ht' hD hG f g hf hg
  have pure := forest_quartic_energy_le m b N roots E D hs ht hD f hf
  change forestSum K roots N F ≤ C*(2*forestGap K roots N (Q 0) (Q 1) +
    B*forestGap K roots N (P 0) (P 1)) at full
  apply full.trans
  calc
    _ ≤ C*(2*((2*Real.log (1+1/(s*t))+41/32)*M) + B*(3*gain^2*M)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left mixed (by norm_num))
        (mul_le_mul_of_nonneg_left pure hB)) hC
    _ = _ := by dsimp [B,C,M]; ring

private theorem mixed_mass_cutoff {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ n : ℕ, ((n:ℝ)+1)^2*(2*(2*Real.log (1+1/δ)+41/32) +
      24*((1/16:ℝ)^n)^2*((8*√δ)⁻¹)^2) ≤ 250*(Real.log (2/δ))^3 := by
  let n := ⌈-Real.log δ⌉₊
  let L := Real.log (2/δ)
  refine ⟨n,?_⟩
  have lform : L = Real.log 2 - Real.log δ := Real.log_div (by norm_num) hδ.ne'
  have nonpos := Real.log_nonpos hδ.le hu
  have ln2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : 1/2 ≤ L := by linarith
  have low : -Real.log δ ≤ n := Nat.le_ceil _
  have high : (n:ℝ) < -Real.log δ+1 := Nat.ceil_lt_add_one (neg_nonneg.mpr nonpos)
  have deg : (n:ℝ)+1 ≤ 5*L := by linarith
  have tail : ((1/16:ℝ)^n)^2 ≤ δ := by
    have base : (1/16:ℝ)^2 ≤ Real.exp (-1) := by
      rw [Real.exp_neg,← one_div]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.exp_one_lt_d9]
    rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
    calc
      _ ≤ (Real.exp (-1))^n := pow_le_pow_left₀ (sq_nonneg _) base n
      _ = Real.exp (-(n:ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ
  have amp : δ*((8*√δ)⁻¹)^2 = 1/64 := by
    rw [_root_.mul_inv_rev,mul_pow,inv_pow,Real.sq_sqrt hδ.le]
    field_simp
    norm_num
  have tail' := (mul_le_mul_of_nonneg_right tail (sq_nonneg ((8*√δ)⁻¹))).trans_eq amp
  have lr : Real.log (1+1/δ) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [add_div',one_mul,div_le_div_iff_of_pos_right hδ] <;> linarith
  have coeff : 2*(2*Real.log (1+1/δ)+41/32)+24*((1/16:ℝ)^n)^2*((8*√δ)⁻¹)^2 ≤ 10*L := by
    linarith only [tail',lr,hL]
  have powDeg := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) deg 2
  calc
    _ ≤ ((n:ℝ)+1)^2*(10*L) := mul_le_mul_of_nonneg_left coeff (sq_nonneg _)
    _ ≤ (5*L)^2*(10*L) := mul_le_mul_of_nonneg_right powDeg (by linarith)
    _ = _ := by change _ = 250*L^3; ring

/-- The mixed Hilbert–Schmidt estimate of Section 7, on a forest of actual
admissible triples, for either endpoint. The constant is absolute. -/
theorem forest_signedMixedMass_le_log_cube (m : ℤ) (b N : ℕ) (roots : Finset Tile) (column : Bool)
    (E G₀ : Finset (ℕ × ℕ)) (D : Finset ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (hG : (if column then s else t)*G₀.card ≤ 2*E.card)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G₀ then 1 else 0) :
    forestSum (m+(b+N:ℕ)+1) roots N (signedMixedMass m column E D s t f g) ≤
      250*(Real.log (2/(s*t)))^3*(squareArea m*E.card) := by
  obtain ⟨n,h⟩ := mixed_mass_cutoff (mul_pos hs ht) ((mul_le_mul hs' ht' ht.le zero_le_one).trans_eq (one_mul _))
  exact (forest_signedMixedMass_le m b N n roots column E G₀ D hs ht hs' ht' hD hG f g hf hg).trans
    (mul_le_mul_of_nonneg_right h (by unfold squareArea; positivity))

end TimeFrequency.DyadicTriangularHilbert

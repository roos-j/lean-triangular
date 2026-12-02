module

public import Triangular.Auto.OffDiagonal.TerminalMass
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The area-weighted sum of four-child energy gaps. The old child energy
uses the mask inherited from its parent. -/
def forestGap (K : ℤ) (roots : Finset Tile) (N : ℕ) (energy old : ℤ → Tile → ℝ) :=
  ∑ n ∈ range N, squareArea (K-n) * ∑ q ∈ descendants roots n,
    ((∑ b : Bool × Bool, old (K-n-1) (q.child b.1 b.2))/4 - energy (K-n) q)

/-- Summing a local loss proportional to discarded density costs the area
of the initial support once over the entire forest, for any finite set
of roots. The terminal squares have level m+b+1. -/
theorem forestGap_le_terminal_add_support (m : ℤ) (b N : ℕ) (roots : Finset Tile)
    (E : Finset (ℕ × ℕ)) (R : ℕ → Finset (ℕ × ℕ)) (hR : Monotone R)
    (hE : R (b+N) ⊆ E) {L : ℝ} (hL : 0 ≤ L) (energy old : ℤ → Tile → ℝ) :
    let d := fun n => b + (N-n)
    let K := m + d 0 + 1
    (∀ q ∈ roots, 0 ≤ energy K q) →
    (∀ n < N, ∀ q ∈ descendants roots (n+1),
      old (K-(n+1:ℕ)) q - energy (K-(n+1:ℕ)) q ≤
        L*((localSupportAtoms 0 (d (n+1)) q (R (d n) \ R (d (n+1)))).card *
          (((2:ℝ)^(d (n+1)+1))⁻¹)^2)) →
    forestGap K roots N energy old ≤
      squareArea (K-N) * ∑ q ∈ descendants roots N, energy (K-N) q +
        L*(squareArea m * E.card) := by
  intro d K root loss
  let mass (f : ℤ → Tile → ℝ) (n : ℕ) :=
    squareArea (K-n)*∑ q ∈ descendants roots n, f (K-n) q
  have positive (k : ℤ) : 0 ≤ squareArea k := by unfold squareArea; positivity
  have root_mass : 0 ≤ mass energy 0 := by
    simpa [mass,descendants] using mul_nonneg (positive K) (sum_nonneg root)
  have step n (hn : n ∈ range N) : mass old (n+1) - mass energy (n+1) ≤
      (L*squareArea m)*((R (d n)).card - ((R (d (n+1))).card : ℝ)) := by
    let c := n+1
    let F := R (d n) \ R (d c)
    have hlt := mem_range.mp hn
    have hk : K-(c:ℕ) = m + d c + 1 := by dsimp [K,d,c]; omega
    have hsub : R (d c) ⊆ R (d n) := hR (by dsimp [d,c]; omega)
    have card : (F.card : ℝ) = (R (d n)).card - ((R (d c)).card : ℝ) := by
      dsimp only [F]
      rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    change squareArea (K-c)*_ - squareArea (K-c)*_ ≤ _
    rw [← mul_sub,← sum_sub_distrib]
    calc
      _ ≤ squareArea (K-c) * ∑ q ∈ descendants roots c,
          L*((localSupportAtoms 0 (d c) q F).card*(((2:ℝ)^(d c+1))⁻¹)^2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (loss n hlt)) (positive _)
      _ = L*(squareArea (m+d c+1) * ∑ q ∈ descendants roots c,
          (localSupportAtoms 0 (d c) q F).card*(((2:ℝ)^(d c+1))⁻¹)^2) := by
        rw [← mul_sum,hk]; ring
      _ ≤ L * (squareArea m * F.card) :=
        mul_le_mul_of_nonneg_left (sum_localSupport_area_le m (d c) 0 _ F) hL
      _ = _ := by rw [card]; ring
  have total := sum_le_sum step
  rw [← mul_sum, sum_range_sub'] at total
  have cap : ((R (d 0)).card : ℝ) ≤ E.card := by
    exact_mod_cast card_le_card (by simpa [d] using hE : R (d 0) ⊆ E)
  have mass_cap : (L*squareArea m)*((R (d 0)).card-((R (d N)).card : ℝ)) ≤
      L*(squareArea m*E.card) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (positive _))
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans cap
  have identity : forestGap K roots N energy old = mass energy N - mass energy 0 +
      ∑ n ∈ range N, (mass old (n+1) - mass energy (n+1)) :=
    telescope_energy K roots N energy old
  rw [identity]
  change _ ≤ mass energy N + _
  linarith only [root_mass,total,mass_cap]

end TimeFrequency.DyadicTriangularHilbert

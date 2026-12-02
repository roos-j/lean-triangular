module

public import Triangular.Auto.OffDiagonal.TwoThreshold
public import Triangular.Auto.OffDiagonal.DensityLayers
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

private theorem commute_triangle_sum {α β γ δ : Type*} [Fintype β] [Fintype γ] [Fintype δ]
    (S : Finset α) (F : β → γ → δ → α → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ a ∈ S, F i j l a) = ∑ a ∈ S, ∑ i, ∑ j, ∑ l, F i j l a := by
  calc
    _ = ∑ i, ∑ j, ∑ a ∈ S, ∑ l, F i j l a :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ a ∈ S, ∑ j, ∑ l, F i j l a :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem gridTriangle_sum_middle {α : Type*} (S : Finset α) (d q f)
    (G : α → ℕ × ℕ → ℝ) (h : ℕ × ℕ → ℝ) :
    gridTriangle d q f (fun p => ∑ a ∈ S, G a p) h = ∑ a ∈ S, gridTriangle d q f (G a) h := by
  simp only [gridTriangle,mul_sum,sum_mul]
  exact commute_triangle_sum _ _

theorem gridTriangle_sum_right {α : Type*} (S : Finset α) (d q f g)
    (H : α → ℕ × ℕ → ℝ) :
    gridTriangle d q f g (fun p => ∑ a ∈ S, H a p) = ∑ a ∈ S, gridTriangle d q f g (H a) := by
  simp only [gridTriangle,mul_sum]
  exact commute_triangle_sum _ _

/-- Summing the two fiber decompositions yields the smallest-support estimate
with an explicit loss in the two layer counts. -/
theorem forest_density_layers (m : ℤ) (b N n l : ℕ) (roots : Finset Tile) (E G H : Finset (ℕ × ℕ))
    (D : Finset ℕ) (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (ng : densityThreshold n * G.card ≤ E.card) (lh : densityThreshold l * H.card ≤ E.card)
    (f g h : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0) (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0) :
    let K := m+(b+N:ℕ)+1
    forestSum K roots N (fun k q => |gridTriangle (k-m-1).toNat q f g h|) ≤
      211000*((n:ℝ)+1)*(l+1)*((n:ℝ)+l+2)^2*(squareArea m*E.card) := by
  intro K
  let T := E.image Prod.swap
  have hT : T.card = E.card := card_image_of_injective _ Prod.swap_injective
  let U := range (n+1)
  let V := range (l+1)
  let g' := fun i => densityPiece E G D n i g
  let h' := fun j => densityPiece T H D l j h
  let A := fun i j k q => |gridTriangle (k-m-1).toNat q f (g' i) (h' j)|
  let B := ((n:ℝ)+l+2)
  let M := squareArea m*E.card
  have hM : 0 ≤ M := by dsimp [M,squareArea]; positivity
  have split d q : |gridTriangle d q f g h| ≤
      ∑ i ∈ U, ∑ j ∈ V, |gridTriangle d q f (g' i) (h' j)| := by
    have eg : g = fun p => ∑ i ∈ U, g' i p := funext fun p => (sum_densityPiece E G D n hg p).symm
    have eh : h = fun p => ∑ j ∈ V, h' j p := funext fun p => (sum_densityPiece T H D l hh p).symm
    calc
      _ = |∑ i ∈ U, ∑ j ∈ V, gridTriangle d q f (g' i) (h' j)| := by
        conv_lhs =>
          rw [eg,eh,gridTriangle_sum_middle]
        simp only [gridTriangle_sum_right]
      _ ≤ _ := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
  have cap i (hi : i ∈ U) j (hj : j ∈ V) : forestSum K roots N (A i j) ≤ 211000*B^2*M := by
    have bound := forest_two_threshold m b N roots E (densityLayer E G D n i) (densityLayer T H D l j)
      D (densityThreshold_pos i) (densityThreshold_pos j) (densityThreshold_le_one i) (densityThreshold_le_one j)
      hD (densityLayer_card E G D n i ng) (hT ▸ densityLayer_card T H D l j (hT.symm ▸ lh))
      f (g' i) (h' j) hf (densityPiece_bound E G D n i hg) (densityPiece_bound T H D l j hh)
      (densityPiece_density E G D n i g) (densityPiece_density T H D l j h)
    apply bound.trans
    rw [log_two_div_thresholds]
    have i' : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have j' : (j:ℝ) ≤ l := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have log1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have bnd : ((i:ℝ)+j+1)*Real.log 2 ≤ B := by
      dsimp [B]; nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)+j+1 by positivity) (sub_nonneg.mpr log1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bnd 2)
      (by norm_num)) hM
  let X := (range N).sigma (descendants roots)
  let w := fun x : (Σ _ : ℕ, Tile) => squareArea (K-x.1)
  let F := fun i j (x : (Σ _ : ℕ, Tile)) => w x * A i j (K-x.1) x.2
  calc
    _ ≤ ∑ x ∈ X, ∑ i ∈ U, ∑ j ∈ V, F i j x := by
      rw [forestSum_eq_sum_sigma]
      apply sum_le_sum; intro x _
      simpa only [F,A,w,mul_sum] using mul_le_mul_of_nonneg_left (split (K-x.1-m-1).toNat x.2)
        (show 0 ≤ w x by dsimp [w,squareArea]; positivity)
    _ = ∑ i ∈ U, ∑ j ∈ V, forestSum K roots N (A i j) := by
      rw [sum_comm]; apply sum_congr rfl; intro i _
      rw [sum_comm]; apply sum_congr rfl; intro j _; rw [forestSum_eq_sum_sigma]
    _ ≤ ∑ _i ∈ U, ∑ _j ∈ V, 211000*B^2*M := sum_le_sum fun i hi => sum_le_sum fun j hj => cap i hi j hj
    _ ≤ _ := by
      simp only [U,V,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      dsimp [B,M]; ring_nf; rfl

end TimeFrequency.DyadicTriangularHilbert

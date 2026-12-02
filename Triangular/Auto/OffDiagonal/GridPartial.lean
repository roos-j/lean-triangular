module

public import Triangular.Auto.OffDiagonal.TwoThreshold
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem mem_descendants_of_ancestor {roots : Finset Tile} (n : ℕ) (q : Tile)
    (hq : Tile.parent^[n] q ∈ roots) : q ∈ descendants roots n := by
  induction n generalizing q with
  | zero => exact hq
  | succ n ih =>
    apply mem_map.mpr
    exact ⟨Tile.parentBitsEquiv q, mem_product.mpr ⟨ih q.parent hq,mem_univ _⟩,
      Tile.parentBitsEquiv.symm_apply_apply q⟩

/-- Any finite choice of tiles between two levels is dominated by a complete
forest on the same levels, for nonnegative summands. -/
theorem partial_le_forest (K : ℤ) (N : ℕ) (P : Finset (ℤ × Tile))
    (hp : ∀ x ∈ P, K-N < x.1 ∧ x.1 ≤ K) (F : ℤ → Tile → ℝ) (hf : ∀ k q, 0 ≤ F k q) :
    ∃ roots, ∑ x ∈ P, squareArea x.1 * F x.1 x.2 ≤ forestSum K roots N F := by
  let n := fun x : ℤ × Tile => (K-x.1).toNat
  let roots := P.image fun x => Tile.parent^[n x] x.2
  let idx := fun x : ℤ × Tile => (⟨n x,x.2⟩ : Σ _ : ℕ, Tile)
  let X := (range N).sigma (descendants roots)
  let v := fun x : (Σ _ : ℕ, Tile) => squareArea (K-x.1)*F (K-x.1) x.2
  have lev x (hx : x ∈ P) : K-(n x:ℤ) = x.1 := by have := hp x hx; dsimp [n]; omega
  have sub : P.image idx ⊆ X := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr ?_,mem_descendants_of_ancestor _ _ (mem_image_of_mem _ hx)⟩
    have := hp x hx; dsimp [idx,n]; omega
  refine ⟨roots, ?_⟩
  rw [forestSum_eq_sum_sigma]
  change _ ≤ ∑ z ∈ X, v z
  calc
    _ = ∑ z ∈ P.image idx, v z := by
      rw [sum_image]
      · exact sum_congr rfl fun x hx => by simp [idx,v,lev x hx]
      · intro a ha b hb eq
        have he := congrArg Sigma.fst eq
        have hq := congrArg (fun z : (Σ _ : ℕ, Tile) => z.2) eq
        change n a = n b at he
        exact Prod.ext (by rw [← lev a ha,← lev b hb,he]) hq
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x _ _ =>
      mul_nonneg (by dsimp [squareArea]; positivity) (hf _ _)

private theorem abs_haarSign (u : Bool) : |haarSign u| = 1 := by cases u <;> norm_num [haarSign]

/-- A single scale already has the smallest-support bound by counting fine
atoms in the first projected plane. -/
theorem gridTriangle_one_level (m : ℤ) (d : ℕ) (T : Finset Tile) (E : Finset (ℕ × ℕ))
    (f g h : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ 1) (hh : ∀ p, |h p| ≤ 1) :
    (∑ q ∈ T, squareArea (m+d+1)*|gridTriangle d q f g h|) ≤ squareArea m * E.card := by
  let w := ((2:ℝ)^(d+1))⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  have pt q : |gridTriangle d q f g h| ≤ (localSupportAtoms 0 d q E).card*w^2 := by
    let ind := fun j l : SignedIndex d => if projectedAtomPair 0 d q j l ∈ E then (1:ℝ) else 0
    have card : ∑ j, ∑ l, ind j l = ((localSupportAtoms 0 d q E).card:ℝ) := by
      simp only [localSupportAtoms, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ← univ_product_univ, sum_product, ind]
    have each (i j l : SignedIndex d) :
        |haarSign i.1 * haarSign j.1 * haarSign l.1 * f (projectedAtomPair 0 d q j l) *
          g (projectedAtomPair 1 d q i l) * h (projectedAtomPair 2 d q i j)| ≤ ind j l := by
      simp only [abs_mul,abs_haarSign,one_mul]
      calc
        _ ≤ |f (projectedAtomPair 0 d q j l)| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)) (hh _) (abs_nonneg _) (by positivity)
        _ ≤ _ := by simpa [ind] using hf (projectedAtomPair 0 d q j l)
    rw [gridTriangle,abs_mul,abs_of_nonneg (pow_nonneg hw.le 3)]
    calc
      _ ≤ w^3 * ∑ _i : SignedIndex d, ∑ j, ∑ l, ind j l := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro i _
        apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro j _
        exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => each i j l)
      _ = _ := by
        simp only [card,sum_const,card_univ,nsmul_eq_mul]
        have size : (Fintype.card (SignedIndex d) : ℝ) = (2:ℝ)^(d+1) := by
          simp [SignedIndex,Fintype.card_prod,pow_succ,mul_comm]
        rw [size]; dsimp [w]; field_simp
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => pt q)
    (by unfold squareArea; positivity)).trans (sum_localSupport_area_le m d 0 T E)

end TimeFrequency.DyadicTriangularHilbert

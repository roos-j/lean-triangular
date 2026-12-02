module

public import Triangular.Auto.OffDiagonal.RestrictedGrid
public import Triangular.Auto.OffDiagonal.GridSymmetry
public import Triangular.Auto.OffDiagonal.LayerPowers
import Mathlib.Tactic

@[expose] public section

open Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

def GridRestrictedAt (a b c C : ℝ) (E G H : Finset (ℕ × ℕ)) : Prop :=
  ∀ (m : ℤ) (P : Finset (ℤ × Tile)), (∀ x ∈ P, m < x.1) →
    ∀ f g h : ℕ × ℕ → ℝ, (∀ p, |f p| ≤ if p ∈ E then 1 else 0) →
      (∀ p, |g p| ≤ if p ∈ G then 1 else 0) → (∀ p, |h p| ≤ if p ∈ H then 1 else 0) →
      partialGrid m P f g h ≤ C*squareArea m*(E.card:ℝ)^a*(G.card:ℝ)^b*(H.card:ℝ)^c

theorem gridRestricted_min {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (abc : a+b+c=1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E G H : Finset (ℕ × ℕ), E.card ≤ G.card → E.card ≤ H.card →
      GridRestrictedAt a b c C E G H := by
  obtain ⟨B,hB,power⟩ := layer_count_power hb hc
  refine ⟨211001*B, by positivity, ?_⟩
  intro E G H hG hH m P hm f g h hf hg hh
  by_cases he : E.card = 0
  · have ef : ∀ p, f p = 0 := by simpa [card_eq_zero.mp he] using hf
    simp [partialGrid,gridTriangle,ef,he,Real.zero_rpow ha.ne']
  have pos : (0:ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero he
  have EG : (E.card:ℝ) ≤ G.card := by exact_mod_cast hG
  have EH : (E.card:ℝ) ≤ H.card := by exact_mod_cast hH
  obtain ⟨n,ng,hn⟩ := exists_density_depth pos EG
  obtain ⟨l,lh,hl⟩ := exists_density_depth pos EH
  have pp := power ((one_le_div pos).mpr EG) ((one_le_div pos).mpr EH) n l hn hl
  have step := partialGrid_layers m P hm n l E G H ng lh f g h hf hg hh
  have id := area_ratio_powers pos (show (0:ℝ) ≤ G.card by positivity) (show (0:ℝ) ≤ H.card by positivity) abc
  apply step.trans
  have hn' : (n:ℝ)+1 ≤ (n:ℝ)+l+2 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hl' : (l:ℝ)+1 ≤ (n:ℝ)+l+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have counts := mul_le_mul hn' hl' (by positivity) (by positivity)
  calc
    _ ≤ 211001*((n:ℝ)+l+2)^4*(squareArea m*E.card) := by
      have mul := mul_le_mul_of_nonneg_right counts
        (show 0 ≤ 211001*((n:ℝ)+l+2)^2*(squareArea m*E.card) by unfold squareArea; positivity)
      linear_combination mul
    _ ≤ 211001*(B*((G.card:ℝ)/E.card)^b*((H.card:ℝ)/E.card)^c)*(squareArea m*E.card) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pp (by norm_num)) (by unfold squareArea; positivity)
    _ = _ := by linear_combination (211001*B*squareArea m)*id

private theorem rotate_grid_bound {E G H : Finset (ℕ × ℕ)} {a b c C : ℝ}
    (bound : GridRestrictedAt b c a C (G.image Prod.swap) (H.image Prod.swap) E) :
    GridRestrictedAt a b c C E G H := by
  intro m P hm f g h hf hg hh
  let rot := fun x : ℤ × Tile => (x.1,x.2.cycle)
  have inj : Function.Injective rot := by
    intro a b e
    change (a.1,a.2.cycle) = (b.1,b.2.cycle) at e
    obtain ⟨ef,es⟩ := Prod.mk.inj e
    exact Prod.ext ef (Tile.cycle_injective es)
  have eq : partialGrid m (P.image rot) (g ∘ Prod.swap) (h ∘ Prod.swap) f = partialGrid m P f g h := by
    simp only [partialGrid,sum_image inj.injOn,rot,gridTriangle_cycle]
  have rotated := bound m (P.image rot) (fun x hx => by obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact hm y hy)
    _ _ _ (swap_bound G g hg) (swap_bound H h hh) hf
  rw [eq,card_image_of_injective _ Prod.swap_injective,card_image_of_injective _ Prod.swap_injective] at rotated
  exact rotated.trans_eq (by ring)

private theorem gridBound_mono {a b c C C' : ℝ} {E G H : Finset (ℕ × ℕ)}
    (hC : C ≤ C') (bound : GridRestrictedAt a b c C E G H) : GridRestrictedAt a b c C' E G H := by
  intro m P hm f g h hf hg hh
  apply (bound m P hm f g h hf hg hh).trans
  have hA : 0 ≤ squareArea m := by unfold squareArea; positivity
  gcongr

theorem gridRestricted {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (abc : a+b+c=1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E G H, GridRestrictedAt a b c C E G H := by
  obtain ⟨C₀,h₀,z⟩ := gridRestricted_min ha hb hc abc
  obtain ⟨C₁,h₁,o⟩ := gridRestricted_min hb hc ha (by linarith)
  obtain ⟨C₂,h₂,t⟩ := gridRestricted_min hc ha hb (by linarith)
  refine ⟨C₀+C₁+C₂,by positivity,?_⟩
  intro E G H
  by_cases e : E.card ≤ G.card ∧ E.card ≤ H.card
  · exact gridBound_mono (by linarith : C₀ ≤ _) (z E G H e.1 e.2)
  by_cases g : G.card ≤ H.card
  · apply gridBound_mono (by linarith : C₁ ≤ C₀+C₁+C₂)
    apply rotate_grid_bound
    apply o <;> simp only [card_image_of_injective _ Prod.swap_injective] <;> omega
  · apply gridBound_mono (by linarith : C₂ ≤ C₀+C₁+C₂)
    apply rotate_grid_bound
    apply rotate_grid_bound
    apply t <;> simp only [card_image_of_injective _ Prod.swap_injective] <;> omega

end TimeFrequency.DyadicTriangularHilbert

module

public import Triangular.Auto.OffDiagonal.LayerMask
public import Triangular.Auto.OffDiagonal.DiscardedEnergy
public import Triangular.Auto.OffDiagonal.Telescoping
import Mathlib.Tactic

@[expose] public section

open Finset Matrix
open scoped MatrixOrder
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The fine-grid point of the projected square specified by two local atom indices. -/
def projectedAtomPair (v : Fin 3) (d : ℕ) (q : Tile) (i j : SignedIndex d) : ℕ × ℕ :=
  let p := Tile.projection v q
  (stepAtomIndex d p.1 i, stepAtomIndex d p.2 j)

/-- At a given level, every fine square belongs to at most one admissible
triple, for any of the three choices of input plane. -/
theorem projectedAtomPair_injective (v : Fin 3) (d : ℕ) :
    Function.Injective (fun x : Tile × SignedIndex d × SignedIndex d =>
      projectedAtomPair v d x.1 x.2.1 x.2.2) := by
  rintro ⟨q,i,j⟩ ⟨q',i',j'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have he := congrArg (fun n => n / 2^(d+1)) h₁
  have hf := congrArg (fun n => n / 2^(d+1)) h₂
  simp only [stepAtomIndex_div] at he hf
  have eq : q = q' := (Tile.projection v).injective (Prod.ext he hf)
  subst q'
  exact Prod.ext rfl (Prod.ext (stepAtomIndex_injective _ _ h₁) (stepAtomIndex_injective _ _ h₂))

/-- Fine squares of a finite support inside one projected tile, in local coordinates. -/
def localSupportAtoms (v : Fin 3) (d : ℕ) (q : Tile) (E : Finset (ℕ × ℕ)) :=
  univ.filter fun z : SignedIndex d × SignedIndex d => projectedAtomPair v d q z.1 z.2 ∈ E

theorem sum_localSupportAtoms_card_le (v : Fin 3) (d : ℕ) (T : Finset Tile) (E : Finset (ℕ × ℕ)) :
    ∑ q ∈ T, (localSupportAtoms v d q E).card ≤ E.card := by
  let P := (T ×ˢ (univ : Finset (SignedIndex d × SignedIndex d))).filter
    fun x => projectedAtomPair v d x.1 x.2.1 x.2.2 ∈ E
  have h : P.card ≤ E.card := card_le_card_of_injOn _ (fun x hx => (mem_filter.mp hx).2)
    (projectedAtomPair_injective v d).injOn
  simpa only [P,localSupportAtoms,Finset.card_filter,Finset.sum_product] using h

theorem squareArea_mul_atomWeight_sq (m : ℤ) (d : ℕ) :
    squareArea (m+d+1) * (((2:ℝ)^(d+1))⁻¹)^2 = squareArea m := by
  have e : (2:ℤ)*(m+d+1) = 2*m + (d+1:ℕ) + (d+1:ℕ) := by push_cast; ring
  simp only [squareArea,e,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  field_simp

/-- Total physical area of the selected fine atoms in any finite set of
projected tiles, including descendants of any finite collection of roots. -/
theorem sum_localSupport_area_le (m : ℤ) (d : ℕ) (v : Fin 3) (T : Finset Tile)
    (E : Finset (ℕ × ℕ)) :
    let w := ((2:ℝ)^(d+1))⁻¹
    squareArea (m+d+1) * ∑ q ∈ T, ((localSupportAtoms v d q E).card : ℝ)*w^2 ≤
      squareArea m * E.card := by
  intro w
  rw [← sum_mul, mul_left_comm, squareArea_mul_atomWeight_sq, mul_comm _ (squareArea m)]
  apply mul_le_mul_of_nonneg_left _ (by unfold squareArea; positivity)
  exact_mod_cast sum_localSupportAtoms_card_le v d T E

/-- Terminal Hilbert–Schmidt mass on one input plane. The matrices may
depend on the square, as happens when the first edge carries an ancestor mask. -/
theorem terminal_gram_mass_le (m : ℤ) (d : ℕ) (v : Fin 3) (T : Finset Tile)
    (E : Finset (ℕ × ℕ)) (J : Tile → Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (a : ℝ) (hJ : ∀ q ∈ T, ∀ i j, |J q i j| ≤
      if projectedAtomPair v d q i j ∈ E then ((2:ℝ)^(d+1))⁻¹*a else 0) :
    squareArea (m+d+1) * ∑ q ∈ T, (J q * (J q)ᵀ).trace ≤ a^2 * (squareArea m * E.card) := by
  let w := ((2:ℝ)^(d+1))⁻¹
  have localBound q (hq : q ∈ T) : (J q * (J q)ᵀ).trace ≤
      a^2 * ((localSupportAtoms v d q E).card*w^2) := by
    rw [trace_mul_comm]
    apply (discarded_entry_sums (J q) (localSupportAtoms v d q E) (by dsimp [w]; positivity) _).2
    simpa [localSupportAtoms] using hJ q hq
  calc
    _ ≤ squareArea (m+d+1) * ∑ q ∈ T, a^2*((localSupportAtoms v d q E).card*w^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum localBound) (by unfold squareArea; positivity)
    _ = a^2*(squareArea (m+d+1)* ∑ q ∈ T, (localSupportAtoms v d q E).card*w^2) := by
      rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_localSupport_area_le m d v T E) (sq_nonneg _)

end TimeFrequency.DyadicTriangularHilbert

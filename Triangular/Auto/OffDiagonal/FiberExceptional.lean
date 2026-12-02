module

public import Triangular.Auto.OffDiagonal.FiberDensity
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The largest section average among the selected depths, with value zero for
an empty truncation. -/
def fiberDensity (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (i : ℕ × ℕ) : ℝ :=
  (insert 0 (D.image fun d => fiberAverage E d i)).max' (insert_nonempty ..)

theorem fiberDensity_le_one (E D i) : fiberDensity E D i ≤ 1 := by
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl|h
  · norm_num
  · obtain ⟨d,_,rfl⟩ := mem_image.mp h; exact fiberAverage_le_one ..

theorem lt_fiberDensity_iff (E D i) {t : ℝ} (ht : 0 ≤ t) :
    t < fiberDensity E D i ↔ ∃ d ∈ D, t < fiberAverage E d i := by
  let A := insert 0 (D.image fun d => fiberAverage E d i)
  have ha : A.Nonempty := insert_nonempty ..
  change t < A.max' ha ↔ _
  constructor
  · intro h
    rcases mem_insert.mp (A.max'_mem ha) with eqn|hin
    · exact (not_lt_of_ge ht (eqn ▸ h)).elim
    · obtain ⟨d,hd,he⟩ := mem_image.mp hin
      exact ⟨_,hd,he ▸ h⟩
  · rintro ⟨d,hd,h⟩
    exact h.trans_le (A.le_max' _ (mem_insert_of_mem (mem_image_of_mem _ hd)))

def fiberCandidates (E : Finset (ℕ × ℕ)) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ E).biUnion fun t => (indexBlock t.1 t.2.1).image fun n => (n ^^^ t.2.2,t.2.2)

/-- Fine square indices in the physical exceptional set. -/
def exceptionalSquares (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (t : ℝ) : Finset (ℕ × ℕ) :=
  (fiberCandidates E D).filter fun i => t < fiberDensity E D i

theorem mem_exceptionalSquares {E D i} {t : ℝ} (ht : 0 ≤ t) :
    i ∈ exceptionalSquares E D t ↔ t < fiberDensity E D i := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  intro h
  refine mem_filter.mpr ⟨?_,h⟩
  obtain ⟨d,hd,hh⟩ := (lt_fiberDensity_iff E D i ht).mp h
  have hpos := ht.trans_lt hh
  rw [fiberAverage,lt_div_iff₀ (by positivity),zero_mul,Nat.cast_pos,card_pos] at hpos
  obtain ⟨x,hx⟩ := hpos
  obtain ⟨hblock,hsection⟩ := mem_inter.mp hx
  have hE := mem_fiberSection.mp hsection
  apply mem_biUnion.mpr
  refine ⟨(d,(x,i.2)),mem_product.mpr ⟨hd,hE⟩,mem_image.mpr ⟨i.1 ^^^ i.2,?_,?_⟩⟩
  · exact mem_indexBlock.mpr (mem_indexBlock.mp hblock).symm
  · simp [Nat.xor_assoc]

theorem exceptionalSquares_card (E D) {t : ℝ} (ht : 0 ≤ t) :
    t * (exceptionalSquares E D t).card ≤ E.card := by
  apply fiber_exceptional_card _ _ ht
  intro i hi
  obtain ⟨d,_,h⟩ := (lt_fiberDensity_iff E D i ht).mp ((mem_exceptionalSquares ht).mp hi)
  exact ⟨d,h.le⟩

def squareUnion (m : ℤ) (s : Finset (ℕ × ℕ)) := ⋃ q ∈ s, gridSquare m q

theorem squareUnion_measure (m : ℤ) (s : Finset (ℕ × ℕ)) :
    μ2 (squareUnion m s) = ENNReal.ofReal (s.card * ((2:ℝ)^m*2^m)) := by
  rw [squareUnion,measure_biUnion_finset (fun i _ j _ hn => gridSquare_disjoint m hn)
    (fun i _ => gridSquare_measurable m i)]
  simp [gridSquare_measure,ENNReal.ofReal_mul (Nat.cast_nonneg _),nsmul_eq_mul]

/-- The physical fiber density is constant on the fine level squares and zero
outside the nonnegative quadrant. -/
def physicalFiberDensity (m : ℤ) (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (x : ℝ × ℝ) : ℝ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then fiberDensity E D (intervalIndex m x.1,intervalIndex m x.2) else 0

theorem physicalFiberDensity_on {m E D i x} (h : x ∈ gridSquare m i) :
    physicalFiberDensity m E D x = fiberDensity E D i := by
  have hx : 0 ≤ x.1 ∧ 0 ≤ x.2 := ⟨le_trans (by positivity) h.1.1,le_trans (by positivity) h.2.1⟩
  have hi : (intervalIndex m x.1,intervalIndex m x.2) = i := by
    by_contra hn
    exact Set.disjoint_left.mp (gridSquare_disjoint m hn)
      ⟨mem_interval_index m hx.1,mem_interval_index m hx.2⟩ h
  simp [physicalFiberDensity,hx,hi]

theorem fiber_superlevel (m E D) {t : ℝ} (ht : 0 ≤ t) :
    {x | t < physicalFiberDensity m E D x} = squareUnion m (exceptionalSquares E D t) := by
  ext x
  constructor
  · intro h
    by_cases hx : 0 ≤ x.1 ∧ 0 ≤ x.2
    · let i := (intervalIndex m x.1,intervalIndex m x.2)
      have hi : x ∈ gridSquare m i := ⟨mem_interval_index m hx.1,mem_interval_index m hx.2⟩
      change t < physicalFiberDensity m E D x at h
      rw [physicalFiberDensity_on hi] at h
      exact Set.mem_iUnion₂.mpr ⟨i,(mem_exceptionalSquares ht).mpr h,hi⟩
    · exact (not_lt_of_ge ht (by simpa [physicalFiberDensity,hx] using h)).elim
  · intro h
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp h
    change t < physicalFiberDensity m E D x
    rw [physicalFiberDensity_on hx]
    exact (mem_exceptionalSquares ht).mp hi

/-- Weak `(1,1)` estimate for the XOR-translated dyadic section maximal function
on the nonnegative coordinate plane, with constant one. -/
theorem physicalFiberDensity_weak_one (m E D) {t : ℝ} (ht : 0 < t) :
    μ2 {x | t < physicalFiberDensity m E D x} ≤ μ2 (squareUnion m E) / ENNReal.ofReal t := by
  rw [fiber_superlevel m E D ht.le, squareUnion_measure,squareUnion_measure]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_right (exceptionalSquares_card E D ht.le) (show 0 ≤ (2:ℝ)^m*2^m by positivity)
  linarith only [this]

end TimeFrequency.DyadicTriangularHilbert

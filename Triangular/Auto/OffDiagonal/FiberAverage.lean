module

public import Triangular.Auto.OffDiagonal.FiberExceptional
import Mathlib.Tactic

public section

open Set MeasureTheory
open scoped ENNReal

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem mem_squareUnion_on {m : ℤ} {E : Finset (ℕ × ℕ)} {i x} (hx : x ∈ gridSquare m i) :
    x ∈ squareUnion m E ↔ i ∈ E := by
  constructor
  · intro h
    obtain ⟨j,hj,hm⟩ := Set.mem_iUnion₂.mp h
    by_contra hi
    exact Set.disjoint_left.mp (gridSquare_disjoint m (fun (h : j = i) => hi (h ▸ hj))) hm hx
  · exact fun hi => Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩

/-- Identification of the discrete fiber average with the normalized Lebesgue
integral along the source section at the XOR-selected interval. -/
theorem fiberAverage_eq_integral (m : ℤ) (d : ℕ) (E : Finset (ℕ × ℕ)) (i : ℕ × ℕ)
    {y : ℝ} (hy : y ∈ interval m i.2) :
    fiberAverage E d i = (2:ℝ)^(-(m+d)) *
      ∫ z in interval (m+d) ((i.1/2^d) ^^^ (i.2/2^d)),
        (squareUnion m E).indicator (1 : ℝ × ℝ → ℝ) (z,y) ∂μ1 := by
  let B := indexBlock d (i.1 ^^^ i.2) ∩ fiberSection E i.2
  let I := interval (m+d) ((i.1/2^d) ^^^ (i.2/2^d))
  let U := ⋃ j ∈ B, interval m j
  have hu : MeasurableSet U := MeasurableSet.biUnion B.countable_toSet fun _ _ => measurableSet_Ico
  have within {j} (hj : j ∈ indexBlock d (i.1 ^^^ i.2)) : interval m j ⊆ I := by
    have he := mem_indexBlock.mp hj
    rw [Nat.xor_div_two_pow] at he
    simpa only [I,he] using interval_subset_parent m d j
  have eqn (z : ℝ) :
      I.indicator (fun z => (squareUnion m E).indicator (1 : ℝ × ℝ → ℝ) (z,y)) z =
        U.indicator (1 : ℝ → ℝ) z := by
    by_cases hz : z ∈ I
    · have hn : 0 ≤ z := le_trans (by positivity) hz.1
      let j := intervalIndex m z
      have hj : z ∈ interval m j := mem_interval_index m hn
      have hblock : j ∈ indexBlock d (i.1 ^^^ i.2) := by
        apply mem_indexBlock.mpr
        rw [Nat.xor_div_two_pow]
        by_contra ne
        exact Set.disjoint_left.mp (interval_disjoint (m+d) ne) (interval_subset_parent m d j hj) hz
      have huv : z ∈ U ↔ (j,i.2) ∈ E := by
        constructor
        · intro h
          obtain ⟨l,hl,hz'⟩ := Set.mem_iUnion₂.mp h
          have he : l=j := by by_contra hn; exact Set.disjoint_left.mp (interval_disjoint m hn) hz' hj
          exact mem_fiberSection.mp (Finset.mem_inter.mp (he ▸ hl : j ∈ B)).2
        · intro h
          exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_inter.mpr ⟨hblock,mem_fiberSection.mpr h⟩,hj⟩
      have he : (z,y) ∈ squareUnion m E ↔ z ∈ U :=
        (mem_squareUnion_on (i := (j,i.2)) ⟨hj,hy⟩).trans huv.symm
      by_cases h : z ∈ U <;> simp [hz,h,he,Set.indicator]
    · have hn : z ∉ U := by
        intro hh; obtain ⟨j,hj,hz'⟩ := Set.mem_iUnion₂.mp hh
        exact hz (within (Finset.mem_inter.mp hj).1 hz')
      simp [hz,hn]
  have calcInt : (∫ z in I, (squareUnion m E).indicator (1 : ℝ × ℝ → ℝ) (z,y) ∂μ1) =
      B.card * (2:ℝ)^m := by
    rw [← integral_indicator (show MeasurableSet I from measurableSet_Ico),
      integral_congr_ae (.of_forall eqn),integral_indicator_one hu,Measure.real]
    have mass : μ1 U = B.card * ENNReal.ofReal ((2:ℝ)^m) := by
      rw [show U = ⋃ j ∈ B, interval m j from rfl,measure_biUnion_finset
        (fun _ _ _ _ ne => interval_disjoint m ne) (fun _ _ => measurableSet_Ico)]
      simp [halfLine_interval,nsmul_eq_mul]
    rw [mass,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)]
  change B.card / (2:ℝ)^d = _ * _
  rw [calcInt,zpow_neg,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_natCast]
  field_simp

end TimeFrequency.DyadicTriangularHilbert

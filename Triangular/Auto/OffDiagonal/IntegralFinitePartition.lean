module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- Integrate a function supported on finitely many disjoint measurable cells,
on each of which it has a specified constant value. -/
theorem integral_eq_sum_of_eqOn_cells {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι]
    (μ : Measure X) (s : ι → Set X) (v : ι → E) (f : X → E)
    (hs : ∀ i, MeasurableSet (s i)) (hfin : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hin : ∀ i, EqOn f (fun _ => v i) (s i))
    (hout : ∀ x, (∀ i, x ∉ s i) → f x = 0) :
    ∫ x, f x ∂μ = ∑ i, μ.real (s i) • v i := by
  classical
  have expand (x : X) : f x = ∑ i, (s i).indicator (fun _ => v i) x := by
    by_cases hx : ∃ i, x ∈ s i
    · obtain ⟨i, hi⟩ := hx
      rw [Finset.sum_eq_single i, indicator_of_mem hi]
      · exact hin i hi
      · intro j _ hji
        exact indicator_of_notMem (Set.disjoint_right.mp (hd hji) hi) _
      · simp
    · simp_all
  calc
    _ = ∫ x, ∑ i, (s i).indicator (fun _ => v i) x ∂μ := integral_congr_ae (.of_forall expand)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (integrableOn_const (hfin i)).integrable_indicator (hs i))]
      simp only [integral_indicator_const _ (hs _)]

end MeasureTheory

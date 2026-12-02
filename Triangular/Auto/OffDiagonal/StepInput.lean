module

public import Triangular.Auto.OffDiagonal.StepTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Triangular.Auto.OffDiagonal.TrilinearInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Triangular.Auto.OffDiagonal.IntegralFinitePartition
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Finset
open scoped ENNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The dyadic square indexed by its two level-`m` intervals. -/
def gridSquare (m : ℤ) (q : ℕ × ℕ) := interval m q.1 ×ˢ interval m q.2

theorem gridSquare_measurable (m : ℤ) (q : ℕ × ℕ) : MeasurableSet (gridSquare m q) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem gridSquare_measure (m : ℤ) (q : ℕ × ℕ) :
    μ2 (gridSquare m q) = ENNReal.ofReal ((2:ℝ)^m * 2^m) := by
  let : SFinite μ1 := by unfold μ1; infer_instance
  rw [gridSquare,μ2,Measure.prod_prod,halfLine_interval,halfLine_interval,ENNReal.ofReal_mul (by positivity)]

theorem interval_disjoint (m : ℤ) : Pairwise fun n k => Disjoint (interval m n) (interval m k) := by
  have aux {n k : ℕ} (h : n < k) : Disjoint (interval m n) (interval m k) := by
    refine Set.disjoint_left.mpr fun x hx hy => hx.2.not_ge ?_
    have h' : (n:ℝ)+1 ≤ k := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans hy.1
  intro n k h
  rcases lt_or_gt_of_ne h with hn | hn
  · exact aux hn
  · exact (aux hn).symm

theorem gridSquare_disjoint (m : ℤ) : Pairwise fun q r => Disjoint (gridSquare m q) (gridSquare m r) := by
  intro q r h
  by_cases hf : q.1 = r.1
  · exact disjoint_prod.mpr (.inr (interval_disjoint m (fun hs => h (Prod.ext hf hs))))
  · exact disjoint_prod.mpr (.inl (interval_disjoint m hf))

/-- A finitely supported dyadic step input with a common atom level. -/
def stepInput (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i : s, (gridSquare m i).indicator (fun _ => v i) x

/-- Evaluation on a grid atom, extended by zero outside the finite list. -/
def stepCoeff (s : Finset (ℕ × ℕ)) (i : ℕ × ℕ) : (s → ℝ) →ₗ[ℝ] ℝ :=
  if h : i ∈ s then LinearMap.proj (⟨i,h⟩ : s) else 0

theorem stepInput_on (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) {i x}
    (hx : x ∈ gridSquare m i) : stepInput m s v x = stepCoeff s i v := by
  classical
  unfold stepInput stepCoeff
  split
  next h =>
    rw [sum_eq_single (⟨i,h⟩ : s), indicator_of_mem hx]
    · rfl
    · intro j _ hj
      exact indicator_of_notMem (Set.disjoint_right.mp (gridSquare_disjoint m
        (fun he => hj (Subtype.ext he))) hx) _
    · simp
  next h =>
    apply sum_eq_zero
    intro j _
    exact indicator_of_notMem (Set.disjoint_right.mp (gridSquare_disjoint m
      (fun (he : j.val = i) => h (he ▸ j.property))) hx) _

theorem memLp_stepInput (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) (p : ℝ≥0∞) :
    MemLp (stepInput m s v) p μ2 := by
  apply memLp_finsetSum
  intro i _
  exact memLp_indicator_const p (gridSquare_measurable m i).nullMeasurableSet (v i)
    (.inr (by rw [gridSquare_measure]; finiteness))

/-- Physical and atomic norms agree, with the area of one square as atom mass. -/
theorem lpNorm_stepInput (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) {a : ℝ} (ha : 0 < a) :
    lpNorm (stepInput m s v) (ENNReal.ofReal a⁻¹) μ2 =
      Real.atomicLpNorm a (fun _ => (2:ℝ)^m * 2^m) v := by
  have ep := memLp_stepInput m s v (ENNReal.ofReal a⁻¹)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top ep.aestronglyMeasurable,
    ENNReal.toReal_ofReal (inv_pos.mpr ha).le, inv_inv, Real.atomicLpNorm]
  congr 1
  rw [integral_eq_sum_of_eqOn_cells μ2 (fun i : s => gridSquare m i) (fun i => |v i|^a⁻¹) _
    (fun i => gridSquare_measurable m i) (fun i => by rw [gridSquare_measure]; finiteness)
    (fun i j hij => gridSquare_disjoint m (fun he => hij (Subtype.ext he)))]
  · simp [Measure.real,gridSquare_measure,ENNReal.toReal_ofReal (show 0 ≤ (2:ℝ)^m * 2^m by positivity)]
  · intro i x hx
    dsimp only
    rw [stepInput_on m s v hx]
    simp [stepCoeff,i.property,Real.norm_eq_abs]
  · intro x hx
    simp [stepInput,indicator_of_notMem (hx _), Real.zero_rpow (inv_pos.mpr ha).ne']

end TimeFrequency.DyadicTriangularHilbert

module

public import Triangular.Auto.OffDiagonal.RefineStep
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Finset Filter Metric
open scoped ENNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem ae_quadrant : ∀ᵐ x ∂μ2, 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  rw [μ2,μ1,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)

private theorem exists_root_square {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f) :
    ∃ M : ℤ, ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → f x ≠ 0 → x ∈ gridSquare M (0,0) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  refine ⟨n,fun x hx hy h => ?_⟩
  have hr : ‖x‖ < R := by simpa using hR (subset_tsupport f h)
  have h₁ := (norm_fst_le x).trans_lt (hr.trans hn)
  have h₂ := (norm_snd_le x).trans_lt (hr.trans hn)
  simpa [gridSquare,interval,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy] using
    (show (0 ≤ x.1 ∧ x.1 < 2^n) ∧ (0 ≤ x.2 ∧ x.2 < 2^n) from
      ⟨⟨hx,by simpa [Real.norm_eq_abs,abs_of_nonneg hx] using h₁⟩,
       ⟨hy,by simpa [Real.norm_eq_abs,abs_of_nonneg hy] using h₂⟩⟩)

/-- Sampling the lower-left corners in a fixed root square uniformly approximates
a continuous compactly supported input on the quadrant and vanishes off that square. -/
private theorem sample_root {f : ℝ × ℝ → ℝ} (hu : UniformContinuous f) (M : ℤ)
    (root : ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → f x ≠ 0 → x ∈ gridSquare M (0,0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsDyadicStep g ∧ ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 →
      ‖(f-g) x‖ ≤ (gridSquare M (0,0)).indicator (fun _ => ε) x := by
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2:ℝ)^M / δ) (by norm_num : (1:ℝ) < 2)
  let m : ℤ := M-n
  have small : (2:ℝ)^m < δ := by
    rw [show m=M-n from rfl,zpow_sub₀ (by norm_num : (2:ℝ)≠0),zpow_natCast,div_lt_iff₀ (by positivity)]
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn
  let s := refineSupport n {(0,0)}
  let corner (q : ℕ × ℕ) : ℝ × ℝ := (2^m*q.1, 2^m*q.2)
  let g := stepInput m s (fun i => f (corner i))
  refine ⟨g,⟨m,s,_,rfl⟩,fun x hx hy => ?_⟩
  let q := (intervalIndex m x.1, intervalIndex m x.2)
  have hq : x ∈ gridSquare m q := ⟨mem_interval_index m hx,mem_interval_index m hy⟩
  have hp := gridSquare_subset_parent m n q hq
  rw [show m+n=M by dsimp [m]; omega] at hp
  have hmem : q ∈ s ↔ x ∈ gridSquare M (0,0) := by
    rw [show s=refineSupport n {(0,0)} from rfl,mem_refineSupport_iff,Finset.mem_singleton]
    constructor
    · rintro he; rwa [he] at hp
    · intro hx
      by_contra h
      exact Set.disjoint_left.mp (gridSquare_disjoint M h) hp hx
  have hdist {x : ℝ} {j : ℕ} (hx : x ∈ interval m j) : dist x (2^m*j) < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have h := hx.2
    change x < 2^m*((j:ℝ)+1) at h
    linarith
  change ‖f x - stepInput m s _ x‖ ≤ _
  rw [stepInput_on _ _ _ hq]
  by_cases hi : q ∈ s
  · rw [indicator_of_mem (hmem.mp hi)]
    simp only [stepCoeff, dite_eq_left hi, LinearMap.proj_apply]
    exact (close (show dist x (corner q) < δ from max_lt (hdist hq.1) (hdist hq.2))).le
  · rw [indicator_of_notMem (mt hmem.mpr hi)]
    have hf : f x = 0 := by by_contra h; exact hi (hmem.mpr (root x hx hy h))
    simp [stepCoeff,hi,hf]

/-- Real compactly supported dyadic step functions are dense on the nonnegative
coordinate plane for every finite `p ≥ 1`. -/
theorem exists_dyadicStep_eLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f p μ2) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsDyadicStep g ∧ eLpNorm (f-g) p μ2 ≤ ENNReal.ofReal ε := by
  have : IsFiniteMeasureOnCompacts μ2 := by unfold μ2 μ1; infer_instance
  obtain ⟨v,hv,err,vc,vm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp'
    (show ENNReal.ofReal (ε/2) ≠ 0 by positivity)
  obtain ⟨M,hr⟩ := exists_root_square hv
  let area := (2:ℝ)^M * 2^M
  let factor := area ^ (1/p.toReal)
  have ha : 0 < area := by dsimp [area]; positivity
  have hfac : 0 < factor := Real.rpow_pos_of_pos ha _
  let δ := (ε/2)/factor
  have hδ : 0 < δ := div_pos (by positivity) hfac
  obtain ⟨g,hg,hclose⟩ := sample_root (hv.uniformContinuous_of_continuous vc) M hr hδ
  obtain ⟨l,s,w,hw⟩ := hg
  have gm : MemLp g p μ2 := hw ▸ memLp_stepInput l s w p
  have hvg : eLpNorm (v-g) p μ2 ≤ ENNReal.ofReal (ε/2) := by
    apply (eLpNorm_mono_ae_real (vm.aestronglyMeasurable.sub gm.aestronglyMeasurable)
      (ae_quadrant.mono fun x h => hclose x h.1 h.2)).trans
    rw [eLpNorm_indicator_const (gridSquare_measurable M (0,0)).nullMeasurableSet (by positivity : p ≠ 0) hp',
      gridSquare_measure,Real.eNorm_eq_ofReal_abs,abs_of_pos hδ,
      ENNReal.ofReal_rpow_of_nonneg ha.le (by positivity),← ENNReal.ofReal_mul hδ.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (div_mul_cancel₀ (ε/2) hfac.ne'))
  refine ⟨g,⟨l,s,w,hw⟩,?_⟩
  calc
    _ = eLpNorm ((f-v)+(v-g)) p μ2 := by congr 1; abel
    _ ≤ eLpNorm (f-v) p μ2 + eLpNorm (v-g) p μ2 := eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := add_le_add err hvg
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end TimeFrequency.DyadicTriangularHilbert

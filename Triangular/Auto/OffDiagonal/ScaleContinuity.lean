module

public import Triangular.Auto.OffDiagonal.OneScale
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

noncomputable section

variable {𝕂 : Type*} [RCLike 𝕂]

theorem integrable_tileIntegrand (k : ℤ) (t : Tile) {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (hg : MemLp G q μ2) (hh : MemLp H r μ2) :
    Integrable (fun x => haarProduct k t x • (F (edgePoint 0 x) * G (edgePoint 1 x) * H (edgePoint 2 x)))
      (tileVolume k t) := by
  let μ := tileVolume k t
  have pull {z : ℝ≥0∞} {A : ℝ × ℝ → 𝕂} (v : Fin 3) (hA : MemLp A z μ2) :
      MemLp (A ∘ edgePoint v) z μ :=
    (eLpNorm_comp_le_of_map_le (measurable_edgePoint v)
      ((tileVolume_marginal k t v).le.trans Measure.restrict_le_self) hA).trans_lt hA
  let e := (p⁻¹+q⁻¹)⁻¹
  have : ENNReal.HolderTriple p q e := ENNReal.HolderTriple.of p q
  have : ENNReal.HolderTriple e r 1 := ⟨by simpa [e] using hs⟩
  have w : MemLp (haarProduct k t) ∞ μ := by
    refine memLp_top_of_bound ?_ 1 ?_
    · have hm (n : ℕ) : Measurable (haar k n) := by
        unfold haar interval
        exact (measurable_const.indicator measurableSet_Ico).sub (measurable_const.indicator measurableSet_Ico)
      unfold haarProduct
      exact (((hm _).comp measurable_fst).mul ((hm _).comp (measurable_fst.comp measurable_snd)) |>.mul ((hm _).comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable
    · exact .of_forall fun x => by rw [Real.norm_eq_abs,abs_haarProduct]; simp only [Set.indicator]; split <;> norm_num
  have fg : MemLp ((F ∘ edgePoint 0)*(G ∘ edgePoint 1)) e μ := (pull 0 hf).mul (pull 1 hg)
  exact (memLp_one_iff_integrable.mp (w.smul (fg.mul (pull 2 hh) : MemLp _ 1 μ)))

theorem localForm_sub_three (k : ℤ) (t : Tile) {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H F' G' H' : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (hg : MemLp G q μ2) (hh : MemLp H r μ2)
    (hf' : MemLp F' p μ2) (hg' : MemLp G' q μ2) (hh' : MemLp H' r μ2) :
    localForm k t F G H - localForm k t F' G' H' =
      localForm k t (F-F') G H + localForm k t F' (G-G') H + localForm k t F' G' (H-H') := by
  simp only [localForm_eq_tileIntegral]
  rw [← integral_sub (integrable_tileIntegrand k t hs hf hg hh) (integrable_tileIntegrand k t hs hf' hg' hh'),
    ← integral_add (integrable_tileIntegrand k t hs (hf.sub hf') hg hh)
      (integrable_tileIntegrand k t hs hf' (hg.sub hg') hh),
    ← integral_add ((integrable_tileIntegrand k t hs (hf.sub hf') hg hh).fun_add
      (integrable_tileIntegrand k t hs hf' (hg.sub hg') hh)) (integrable_tileIntegrand k t hs hf' hg' (hh.sub hh'))]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [Pi.sub_apply, ← smul_sub, ← smul_add]
    congr 1
    ring

/-- The absolute sum of changes in all local integrals at one scale is controlled
by the three input distances. -/
theorem oneScale_difference (k : ℤ) {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H F' G' H' : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (hg : MemLp G q μ2) (hh : MemLp H r μ2)
    (hf' : MemLp F' p μ2) (hg' : MemLp G' q μ2) (hh' : MemLp H' r μ2) :
    ∑' t, ‖localForm k t F G H - localForm k t F' G' H'‖ₑ ≤
      eLpNorm (F-F') p μ2 * eLpNorm G q μ2 * eLpNorm H r μ2 +
      eLpNorm F' p μ2 * eLpNorm (G-G') q μ2 * eLpNorm H r μ2 +
      eLpNorm F' p μ2 * eLpNorm G' q μ2 * eLpNorm (H-H') r μ2 := by
  have h (t : Tile) := localForm_sub_three k t hs hf hg hh hf' hg' hh'
  simp_rw [h]
  apply le_trans (tsum_le_tsum (fun t => (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)))
  rw [tsum_add,tsum_add]
  exact add_le_add (add_le_add (oneScale_holder hs (hf.sub hf') hg hh k)
    (oneScale_holder hs hf' (hg.sub hg') hh k)) (oneScale_holder hs hf' hg' (hh.sub hh') k)

/-- A uniform bound on one approximating triple passes to the absolute form
with an explicit error proportional to the finite number of scales. -/
theorem absoluteForm_le_add_error (S : Finset ℤ) {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H F' G' H' : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (hg : MemLp G q μ2) (hh : MemLp H r μ2)
    (hf' : MemLp F' p μ2) (hg' : MemLp G' q μ2) (hh' : MemLp H' r μ2) :
    absoluteForm S F G H ≤ absoluteForm S F' G' H' + S.card *
      (eLpNorm (F-F') p μ2 * eLpNorm G q μ2 * eLpNorm H r μ2 +
       eLpNorm F' p μ2 * eLpNorm (G-G') q μ2 * eLpNorm H r μ2 +
       eLpNorm F' p μ2 * eLpNorm G' q μ2 * eLpNorm (H-H') r μ2) := by
  unfold absoluteForm
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  refine le_trans ?_ (add_le_add_right (oneScale_difference k hs hf hg hh hf' hg' hh') _)
  rw [← tsum_add]
  apply tsum_le_tsum
  intro t
  calc
    _ = ‖localForm k t F' G' H' + (localForm k t F G H - localForm k t F' G' H')‖ₑ := by
      rw [add_comm, sub_add_cancel]
    _ ≤ _ := eNorm_add_le _ _

end
end TimeFrequency.DyadicTriangularHilbert

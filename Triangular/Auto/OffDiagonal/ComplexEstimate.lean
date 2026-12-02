module

public import Triangular.Auto.OffDiagonal.RealEstimate
public import Triangular.Auto.OffDiagonal.Estimate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

variable {𝕂 : Type*} [RCLike 𝕂]

private noncomputable def component (b : Bool) (F : ℝ × ℝ → 𝕂) (x : ℝ × ℝ) : ℝ :=
  if b then RCLike.im (F x) else RCLike.re (F x)

private noncomputable def phase (b : Bool) : 𝕂 := if b then RCLike.I else 1

private theorem component_mem {p : ℝ≥0∞} {F : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (b : Bool) :
    MemLp (component b F) p μ2 := by cases b; exact hf.re; exact hf.im

private theorem component_bound {p : ℝ≥0∞} {F : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (b : Bool) :
    eLpNorm (component b F) p μ2 ≤ eLpNorm F p μ2 := by
  apply eLpNorm_mono (component_mem hf b).aestronglyMeasurable
  intro x
  cases b
  · exact RCLike.norm_re_le_norm _
  · exact RCLike.norm_im_le_norm _

private theorem phase_bound (b : Bool) : ‖(phase b : 𝕂)‖ₑ ≤ 1 := by
  rw [← ofReal_norm,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  cases b
  · simp [phase]
  · simp [phase,RCLike.norm_I]; split <;> norm_num

private abbrev Parts := Bool × Bool × Bool

private theorem localForm_components (k : ℤ) (t : Tile) {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (hg : MemLp G q μ2) (hh : MemLp H r μ2) :
    ‖localForm k t F G H‖ₑ ≤ ∑ b : Parts,
      ‖localForm k t (component b.1 F) (component b.2.1 G) (component b.2.2 H)‖ₑ := by
  let w (b : Parts) : 𝕂 := phase b.1 * phase b.2.1 * phase b.2.2
  let val (b : Parts) (x) : ℝ := haarProduct k t x •
    (component b.1 F (edgePoint 0 x) * component b.2.1 G (edgePoint 1 x) * component b.2.2 H (edgePoint 2 x))
  have integ (b) : Integrable (fun x => w b * (val b x : 𝕂)) (tileVolume k t) :=
    ((integrable_tileIntegrand k t hs (component_mem hf b.1) (component_mem hg b.2.1)
      (component_mem hh b.2.2)).ofReal).const_mul _
  have expand (x) : haarProduct k t x • (F (edgePoint 0 x)*G (edgePoint 1 x)*H (edgePoint 2 x)) =
      ∑ b : Parts, w b * (val b x : 𝕂) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,val,component,phase,Bool.false_eq_true,
      ite_false,ite_true,smul_eq_mul,RCLike.ofReal_mul,RCLike.real_smul_eq_coe_mul,one_mul,mul_one]
    conv_lhs =>
      rw [← RCLike.re_add_im (F _), ← RCLike.re_add_im (G _), ← RCLike.re_add_im (H _)]
    ring
  rw [localForm_eq_tileIntegral]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun b _ => integ b)]
  apply (eNorm_sum_le _ _).trans
  apply sum_le_sum
  intro b _
  rw [integral_const_mul,integral_ofReal,eNorm_mul,localForm_eq_tileIntegral]
  have hw : ‖w b‖ₑ ≤ 1 := by
    simpa only [w,eNorm_mul,one_mul] using
      (mul_le_mul' (mul_le_mul' (phase_bound (𝕂 := 𝕂) b.1) (phase_bound b.2.1)) (phase_bound b.2.2))
  change _ ≤ ‖∫ x, val b x ∂tileVolume k t‖ₑ
  rw [← ofReal_norm (RCLike.ofReal _ : 𝕂),RCLike.norm_ofReal,← Real.eNorm_eq_ofReal_abs]
  exact (mul_le_mul' hw le_rfl).trans_eq (one_mul _)

/-- Real and complex inputs obey the same full Hölder range after an absolute
factor of eight, once the restricted step estimates hold. -/
theorem fullHolderEstimate_of_restricted
    (H : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c=1 →
      ∃ C, 0 ≤ C ∧ RestrictedStepEstimate C a b c) : FiniteFullHolderEstimate := by
  intro p q r hp hq hr hs
  obtain ⟨C,hC⟩ := real_holder_of_restricted H hp hq hr hs
  refine ⟨8*C,fun 𝕂 _ S F G H hf hg hh => ?_⟩
  have ex := holder_exponents_ofReal (by linarith) (by linarith) (by linarith) hs
  let V (b : Parts) := absoluteForm S (component b.1 F) (component b.2.1 G) (component b.2.2 H)
  have hv (b : Parts) : V b ≤ C * eLpNorm F (.ofReal p) μ2 * eLpNorm G (.ofReal q) μ2 *
      eLpNorm H (.ofReal r) μ2 :=
    (hC S _ _ _ (component_mem hf _) (component_mem hg _) (component_mem hh _)).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (component_bound hf _)) (component_bound hg _)) (component_bound hh _))
  calc
    _ ≤ ∑ b : Parts, V b := by
      unfold V absoluteForm
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      refine (tsum_le_tsum fun t => localForm_components k t ex hf hg hh).trans_eq ?_
      exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
    _ ≤ ∑ _b : Parts, (C : ℝ≥0∞) * eLpNorm F (.ofReal p) μ2 * eLpNorm G (.ofReal q) μ2 *
        eLpNorm H (.ofReal r) μ2 := sum_le_sum fun b _ => hv b
    _ = _ := by simp [Parts,Fintype.card_prod,nsmul_eq_mul,mul_assoc]

end TimeFrequency.DyadicTriangularHilbert

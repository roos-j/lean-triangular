module

public import Triangular.Auto.OffDiagonal.StrongStep
public import Triangular.Auto.OffDiagonal.StepDensity
public import Triangular.Auto.OffDiagonal.ScaleContinuity
import Mathlib.Tactic

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem holder_exponents_ofReal {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p⁻¹+q⁻¹+r⁻¹=1) :
    (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal r)⁻¹ = 1 := by
  rw [← ENNReal.ofReal_inv_of_pos hp,← ENNReal.ofReal_inv_of_pos hq,← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    hs,ENNReal.ofReal_one]

/-- The scale-uniform estimate on real `Lᵖ` inputs follows from the restricted
dyadic step estimates. Density and the continuity argument retain the step constant. -/
theorem real_holder_of_restricted
    (H : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c=1 →
      ∃ C, 0 ≤ C ∧ RestrictedStepEstimate C a b c)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : p⁻¹+q⁻¹+r⁻¹=1) :
    ∃ C : ℝ≥0, ∀ (S : Finset ℤ) (F G H : ℝ × ℝ → ℝ),
      MemLp F (.ofReal p) μ2 → MemLp G (.ofReal q) μ2 → MemLp H (.ofReal r) μ2 →
      absoluteForm S F G H ≤ (C : ℝ≥0∞) * eLpNorm F (.ofReal p) μ2 *
        eLpNorm G (.ofReal q) μ2 * eLpNorm H (.ofReal r) μ2 := by
  obtain ⟨C,step⟩ := dyadicStep_holder_of_restricted H hp hq hr hs
  refine ⟨C,fun S F G H hf hg hh => ?_⟩
  let A := lpNorm F (.ofReal p) μ2
  let B := lpNorm G (.ofReal q) μ2
  let D := lpNorm H (.ofReal r) μ2
  have hA : 0 ≤ A := lpNorm_nonneg
  have hB : 0 ≤ B := lpNorm_nonneg
  have hD : 0 ≤ D := lpNorm_nonneg
  let major (δ : ℝ) := C*(A+δ)*(B+δ)*(D+δ) +
    S.card * (δ*B*D + (A+δ)*δ*D + (A+δ)*(B+δ)*δ)
  have bound (δ : ℝ) (hd : 0 < δ) : absoluteForm S F G H ≤ ENNReal.ofReal (major δ) := by
    have app {z : ℝ} (hz : 1 < z) (V : ℝ × ℝ → ℝ) (hv : MemLp V (.ofReal z) μ2) :
        ∃ v, IsDyadicStep v ∧ MemLp v (.ofReal z) μ2 ∧
          eLpNorm (V-v) (.ofReal z) μ2 ≤ ENNReal.ofReal δ ∧
          eLpNorm v (.ofReal z) μ2 ≤ ENNReal.ofReal (lpNorm V (.ofReal z) μ2 + δ) := by
      have hz' : 1 ≤ ENNReal.ofReal z := by simpa using ENNReal.ofReal_le_ofReal hz.le
      obtain ⟨v,vs,err⟩ := exists_dyadicStep_eLpNorm_sub_le hz' ENNReal.ofReal_ne_top hv hd
      have vm : MemLp v (.ofReal z) μ2 := by
        obtain ⟨l,s,w,rfl⟩ := vs; exact memLp_stepInput ..
      refine ⟨v,vs,vm,err,?_⟩
      rw [ENNReal.ofReal_add lpNorm_nonneg hd.le, ofReal_lpNorm hv]
      calc
        _ = eLpNorm (V - (V-v)) (.ofReal z) μ2 := by congr 1; abel
        _ ≤ _ := (eLpNorm_sub_le hz').trans (add_le_add le_rfl err)
    obtain ⟨f,fs,fm,df,bf⟩ := app hp F hf
    obtain ⟨g,gs,gm,dg,bg⟩ := app hq G hg
    obtain ⟨h,hs',hm,dh,bh⟩ := app hr H hh
    have ex := holder_exponents_ofReal (by linarith) (by linarith) (by linarith) hs
    apply (absoluteForm_le_add_error S ex hf hg hh fm gm hm).trans
    have st := step S _ _ _ fs gs hs'
    have bB : eLpNorm G (.ofReal q) μ2 = ENNReal.ofReal B := (ofReal_lpNorm hg).symm
    have bD : eLpNorm H (.ofReal r) μ2 = ENNReal.ofReal D := (ofReal_lpNorm hh).symm
    rw [bB,bD]
    simp (disch := positivity) only [major,ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_add hA hd.le] at bf
    rw [ENNReal.ofReal_add hB hd.le] at bg
    rw [ENNReal.ofReal_add hD hd.le] at bh
    exact add_le_add (st.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl bf) bg) bh))
      (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' (mul_le_mul' df le_rfl) le_rfl)
        (mul_le_mul' (mul_le_mul' bf dg) le_rfl)) (mul_le_mul' (mul_le_mul' bf bg) dh)))
  have ct : Continuous major := by dsimp [major]; fun_prop
  have lim := ENNReal.tendsto_ofReal (ct.continuousAt (x := 0)).tendsto
  have le := le_of_tendsto_of_tendsto tendsto_const_nhds (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.mem_of_superset self_mem_nhdsWithin bound)
  simpa (disch := positivity) [major,ENNReal.ofReal_mul,A,B,D,ofReal_lpNorm hf,ofReal_lpNorm hg,ofReal_lpNorm hh] using le

end TimeFrequency.DyadicTriangularHilbert

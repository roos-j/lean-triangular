module

public import Triangular.Auto.OffDiagonal.StepFunctional
public import Triangular.Auto.OffDiagonal.RefineStep
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The restricted estimate on three finite unions of level-`m` dyadic squares,
measured by the sum of their atom areas. -/
def RestrictedStepEstimate (C a b c : ℝ) : Prop :=
  ∀ (m : ℤ) (s : Finset (ℕ × ℕ)) (S : Finset ℤ), (∀ k ∈ S, m < k) →
    ∀ (I J L : Finset s) (f g h : s → ℝ),
      (∀ i, |f i| ≤ if i ∈ I then 1 else 0) →
      (∀ i, |g i| ≤ if i ∈ J then 1 else 0) →
      (∀ i, |h i| ≤ if i ∈ L then 1 else 0) →
      absoluteForm S (stepInput m s f) (stepInput m s g) (stepInput m s h) ≤ ENNReal.ofReal
        (C * (∑ _i ∈ I, (2:ℝ)^m * 2^m)^a * (∑ _i ∈ J, (2:ℝ)^m * 2^m)^b *
          (∑ _i ∈ L, (2:ℝ)^m * 2^m)^c)

private theorem restricted_partial {a b c C : ℝ} (hC : 0 ≤ C) (H : RestrictedStepEstimate C a b c)
    (m : ℤ) (s : Finset (ℕ × ℕ)) (S : Finset ℤ) (hm : ∀ k ∈ S, m < k)
    (u : Finset (S × Tile)) (σ : S × Tile → ℝ) (hσ : ∀ t, |σ t| ≤ 1) :
    Real.TrilinearRestrictedBound (fun _ => (2:ℝ)^m*2^m) (stepPartialMap m s S u σ) C a b c := by
  apply Real.TrilinearRestrictedBound.of_unit
  intro I J L f g h hf hg hh
  let z := fun t : S × Tile => localForm t.1.val t.2 (stepInput m s f) (stepInput m s g) (stepInput m s h)
  have h := H m s S hm I J L f g h hf hg hh
  rw [absoluteForm_eq_iSup_partial] at h
  have hu := (le_iSup_of_le u le_rfl).trans h
  have hs : (∑ t ∈ u, |z t|) ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu
  rw [stepPartialMap_apply m s S hm]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun t _ =>
    (show ‖σ t * z t‖ ≤ |z t| by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hσ t))).trans hs)

/-- The article's restricted estimates imply strong type for real dyadic step inputs.
The same constant works for all finite scale sets, atom levels and supports. -/
theorem strong_step_of_restricted
    (H : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c=1 →
      ∃ C, 0 ≤ C ∧ RestrictedStepEstimate C a b c)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a+b+c=1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℤ) (s : Finset (ℕ × ℕ)) (S : Finset ℤ), (∀ k ∈ S, m < k) →
      ∀ f g h : s → ℝ, absoluteForm S (stepInput m s f) (stepInput m s g) (stepInput m s h) ≤
      ENNReal.ofReal (D * lpNorm (stepInput m s f) (ENNReal.ofReal a⁻¹) μ2 *
        lpNorm (stepInput m s g) (ENNReal.ofReal b⁻¹) μ2 *
        lpNorm (stepInput m s h) (ENNReal.ofReal c⁻¹) μ2) := by
  classical
  obtain ⟨θ,K,hθ,h₀,h₁,h₂,hK,HK⟩ := Real.trilinear_restricted_to_strong.{0,0} ha hb hc habc
  let shifts : Finset ℝ := {θ,-θ}
  have mag (r : shifts) : -θ ≤ r.val ∧ r.val ≤ θ := by
    have hr : r.val = θ ∨ r.val = -θ := by simpa only [shifts,mem_insert,mem_singleton] using r.property
    rcases hr with hEq|hEq <;> rw [hEq] <;> constructor <;> linarith
  have existsC (r t : shifts) : ∃ C, 0 ≤ C ∧ RestrictedStepEstimate C (a-r-t) (b+r) (c+t) :=
    H _ _ _ (by have := mag r; have := mag t; linarith) (by have := mag r; linarith)
      (by have := mag t; linarith) (by linarith)
  choose C hC hR using existsC
  let C₀ := ∑ r, ∑ t, C r t
  have hC₀ : 0 ≤ C₀ := sum_nonneg fun r _ => sum_nonneg fun t _ => hC r t
  have upper (r t : shifts) : C r t ≤ C₀ :=
    (single_le_sum (fun j _ => hC r j) (mem_univ t)).trans
      (single_le_sum (fun i _ => sum_nonneg fun j _ => hC i j) (mem_univ r))
  refine ⟨C₀*K,mul_nonneg hC₀ hK,fun m s S hm f g h => ?_⟩
  rw [absoluteForm_eq_iSup_partial, lpNorm_stepInput _ _ _ ha, lpNorm_stepInput _ _ _ hb,
    lpNorm_stepInput _ _ _ hc]
  apply iSup_le
  intro u
  let z := fun t : S × Tile => localForm t.1.val t.2 (stepInput m s f) (stepInput m s g) (stepInput m s h)
  let σ (t : S × Tile) : ℝ := if z t < 0 then -1 else 1
  have hσ (t) : |σ t| ≤ 1 := by dsimp [σ]; split <;> norm_num
  have bound := HK s ℝ (fun _ => (2:ℝ)^m*2^m) (stepPartialMap m s S u σ) C₀ (fun _ => by positivity) hC₀
  apply ENNReal.ofReal_le_ofReal
  have normalized (r t : shifts) := restricted_partial (hC r t) (hR r t) m s S hm u σ hσ
  have HR (r) (hr : r ∈ shifts) (t) (ht : t ∈ shifts) :
      Real.TrilinearRestrictedBound (fun _ => (2:ℝ)^m*2^m) (stepPartialMap m s S u σ) C₀
        (a-r-t) (b+r) (c+t) := by
    intro I J L f g h A B D p q v hf hg hh
    apply (normalized ⟨r,hr⟩ ⟨t,ht⟩ I J L f g h A B D p q v hf hg hh).trans
    gcongr
    exact upper ⟨r,hr⟩ ⟨t,ht⟩
  have h' := bound HR f g h
  rw [stepPartialMap_apply m s S hm] at h'
  have eqn (t) : σ t * z t = |z t| := by
    dsimp [σ]; split
    next ht => simp [abs_of_neg ht]
    next ht => simp [abs_of_nonneg (le_of_not_gt ht)]
  change ‖∑ t ∈ u, σ t * z t‖ ≤ _ at h'
  simpa only [eqn,Real.norm_of_nonneg (sum_nonneg fun t _ => abs_nonneg (z t))] using h'

/-- Restricted estimates imply the scale-uniform estimate of the article for
arbitrary real compactly supported dyadic step inputs and the physical `eLpNorm`. -/
theorem dyadicStep_holder_of_restricted
    (H : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c=1 →
      ∃ C, 0 ≤ C ∧ RestrictedStepEstimate C a b c)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hsum : p⁻¹+q⁻¹+r⁻¹=1) :
    ∃ C : ℝ≥0, ∀ (S : Finset ℤ) (F G H : ℝ × ℝ → ℝ),
      IsDyadicStep F → IsDyadicStep G → IsDyadicStep H →
      absoluteForm S F G H ≤ (C : ℝ≥0∞) * eLpNorm F (ENNReal.ofReal p) μ2 *
        eLpNorm G (ENNReal.ofReal q) μ2 * eLpNorm H (ENNReal.ofReal r) μ2 := by
  obtain ⟨D,hD,hd⟩ := strong_step_of_restricted H (inv_pos.mpr (by linarith : 0 < p))
    (inv_pos.mpr (by linarith : 0 < q)) (inv_pos.mpr (by linarith : 0 < r)) hsum
  refine ⟨NNReal.mk D hD,fun S F G H hf hg hh => ?_⟩
  obtain ⟨m,s,f,g,h,hm,rfl,rfl,rfl⟩ := common_step_grid S hf hg hh
  have bound := hd m s S hm f g h
  simpa only [inv_inv,ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hD lpNorm_nonneg) lpNorm_nonneg),
    ENNReal.ofReal_mul (mul_nonneg hD lpNorm_nonneg), ENNReal.ofReal_mul hD,
    ofReal_lpNorm (memLp_stepInput ..), ENNReal.ofReal_eq_coe_nnreal hD] using bound

end TimeFrequency.DyadicTriangularHilbert

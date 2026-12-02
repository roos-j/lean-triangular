module

public import Triangular.Auto.OffDiagonal.GridHolder
public import Triangular.Auto.OffDiagonal.ComplexEstimate
import Mathlib.Tactic

@[expose] public section

open Finset
open scoped ENNReal NNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

private theorem stepCoeff_bound (s : Finset (ℕ × ℕ)) (I : Finset s) (f : s → ℝ)
    (hf : ∀ i, |f i| ≤ if i ∈ I then 1 else 0) p :
    |stepCoeff s p f| ≤ if p ∈ I.image Subtype.val then 1 else 0 := by
  by_cases hp : p ∈ s
  · let i : s := ⟨p,hp⟩
    have eq : p ∈ I.image Subtype.val ↔ i ∈ I := by
      constructor
      · intro h; obtain ⟨j,hj,ej⟩ := mem_image.mp h
        exact (Subtype.ext ej : j=i) ▸ hj
      · exact fun hi => mem_image.mpr ⟨i,hi,rfl⟩
    simpa [stepCoeff,hp,eq,i] using hf i
  · have hi : p ∉ I.image Subtype.val := by
      intro h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact hp i.property
    simp [stepCoeff,hp,hi]

private theorem absoluteForm_step_le_of_partialGrid (m : ℤ) (s : Finset (ℕ × ℕ))
    (S : Finset ℤ) (hm : ∀ k ∈ S, m < k) (f g h : s → ℝ) (B : ℝ)
    (bound : ∀ P, (∀ x ∈ P, m < x.1) → partialGrid m P
      (fun p => stepCoeff s p f) (fun p => stepCoeff s p g) (fun p => stepCoeff s p h) ≤ B) :
    absoluteForm S (stepInput m s f) (stepInput m s g) (stepInput m s h) ≤ ENNReal.ofReal B := by
  rw [absoluteForm_eq_iSup_partial]
  apply iSup_le
  intro u
  apply ENNReal.ofReal_le_ofReal
  let unwrap := fun x : S × Tile => (x.1.val,x.2)
  have inj : Function.Injective unwrap := by
    intro a b e
    change (a.1.val,a.2) = (b.1.val,b.2) at e
    obtain ⟨ef,es⟩ := Prod.mk.inj e
    exact Prod.ext (Subtype.ext ef) es
  let P := u.image unwrap
  have lev x (hx : x ∈ P) : m < x.1 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx; exact hm _ y.1.property
  let cf := fun (v : s → ℝ) p => stepCoeff s p v
  have eqPartial : partialGrid m P (cf f) (cf g) (cf h) =
      ∑ t ∈ u, |localForm t.1.val t.2 (stepInput m s f) (stepInput m s g) (stepInput m s h)| := by
    rw [partialGrid,show P = u.image unwrap from rfl,sum_image inj.injOn]
    apply sum_congr rfl; intro x _
    let d := (x.1.val-m-1).toNat
    have he : m+(d:ℤ)+1 = x.1.val := by have := hm _ x.1.property; dsimp [d]; omega
    have loc := localForm_step_eq_gridTriangle m d x.2 s f g h
    rw [he] at loc
    rw [loc,abs_mul,abs_of_nonneg (show 0 ≤ squareArea x.1.val by unfold squareArea; positivity)]
  exact eqPartial ▸ bound P lev

/-- The logarithmic smallest-support estimate for real step inputs. The inputs
are given on a common dyadic grid finer than every scale in the sum. -/
theorem restrictedStep_log (m : ℤ) (s : Finset (ℕ × ℕ)) (S : Finset ℤ) (hm : ∀ k ∈ S, m < k)
    (I J L : Finset s) (he : 0 < I.card) (eg : I.card ≤ J.card) (eh : I.card ≤ L.card)
    (f g h : s → ℝ) (hf : ∀ i, |f i| ≤ if i ∈ I then 1 else 0)
    (hg : ∀ i, |g i| ≤ if i ∈ J then 1 else 0) (hh : ∀ i, |h i| ≤ if i ∈ L then 1 else 0) :
    let R := (J.card:ℝ)/I.card
    let T := (L.card:ℝ)/I.card
    absoluteForm S (stepInput m s f) (stepInput m s g) (stepInput m s h) ≤ ENNReal.ofReal
      ((211001*1024)*(squareArea m*I.card)*Real.log (2*R)*Real.log (2*T)*(Real.log (2*R*T))^2) := by
  intro R T
  apply absoluteForm_step_le_of_partialGrid m s S hm
  intro P hP
  have card (U : Finset s) : (U.image Subtype.val).card = U.card := card_image_of_injective _ Subtype.val_injective
  simpa only [card] using partialGrid_log m P hP (I.image Subtype.val) (J.image Subtype.val) (L.image Subtype.val)
    (by rwa [card]) (by rwa [card,card]) (by rwa [card,card]) _ _ _
    (stepCoeff_bound s I f hf) (stepCoeff_bound s J g hg) (stepCoeff_bound s L h hh)

/-- The uniform restricted estimate on finite unions of dyadic squares. -/
theorem restrictedStepEstimate {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (abc : a+b+c=1) :
    ∃ C : ℝ, 0 ≤ C ∧ RestrictedStepEstimate C a b c := by
  obtain ⟨C,hC,bound⟩ := gridRestricted ha hb hc abc
  refine ⟨C,hC,?_⟩
  intro m s S hm I J L f g h hf hg hh
  apply absoluteForm_step_le_of_partialGrid m s S hm
  intro P lev
  apply (bound (I.image Subtype.val) (J.image Subtype.val) (L.image Subtype.val) m P lev
    _ _ _ (stepCoeff_bound s I f hf) (stepCoeff_bound s J g hg) (stepCoeff_bound s L h hh)).trans_eq
  have A : 0 < squareArea m := by unfold squareArea; positivity
  have area : ((2:ℝ)^m)*2^m = squareArea m := by rw [squareArea,two_mul,zpow_add₀ (by norm_num)]
  have combine : (squareArea m)^a*(squareArea m)^b*(squareArea m)^c = squareArea m := by
    rw [← Real.rpow_add A,← Real.rpow_add A,abc,Real.rpow_one]
  simp only [card_image_of_injective _ Subtype.val_injective, sum_const,nsmul_eq_mul, area,
    Real.mul_rpow (by positivity : (0:ℝ) ≤ I.card) A.le,Real.mul_rpow (by positivity : (0:ℝ) ≤ J.card) A.le,
    Real.mul_rpow (by positivity : (0:ℝ) ≤ L.card) A.le]
  linear_combination -(C*(I.card:ℝ)^a*(J.card:ℝ)^b*(L.card:ℝ)^c)*combine

/-- The full Hölder-range theorem for the dyadic triangular Hilbert form.
The finite constant is uniform over finite scale sets and over real and complex inputs. -/
theorem finiteFullHolderEstimate : FiniteFullHolderEstimate :=
  fullHolderEstimate_of_restricted fun _ _ _ ha hb hc abc => restrictedStepEstimate ha hb hc abc

/-- The same exponent-dependent bound for arbitrary signs or contractions on each tile. -/
theorem signedHolderEstimate {p q r : ℝ} (hp : 1<p) (hq : 1<q) (hr : 1<r)
    (hs : p⁻¹+q⁻¹+r⁻¹=1) :
    ∃ C : ℝ≥0, ∀ (𝕂 : Type) [RCLike 𝕂] (S : Finset ℤ) (c : ℤ → Tile → 𝕂),
      (∀ k ∈ S, ∀ t, ‖c k t‖ₑ ≤ 1) → ∀ F G H : ℝ × ℝ → 𝕂,
      MeasureTheory.MemLp F (.ofReal p) μ2 → MeasureTheory.MemLp G (.ofReal q) μ2 →
      MeasureTheory.MemLp H (.ofReal r) μ2 →
      ‖∑ k ∈ S, ∑' t, c k t * localForm k t F G H‖ₑ ≤ (C : ℝ≥0∞) *
        MeasureTheory.eLpNorm F (.ofReal p) μ2 * MeasureTheory.eLpNorm G (.ofReal q) μ2 *
          MeasureTheory.eLpNorm H (.ofReal r) μ2 := by
  obtain ⟨C,bound⟩ := finiteFullHolderEstimate p q r hp hq hr hs
  exact ⟨C,fun 𝕂 _ S c hc F G H hf hg hh =>
    (signedForm_le_absoluteForm S c hc F G H).trans (bound 𝕂 S F G H hf hg hh)⟩

open MeasureTheory

private theorem absoluteForm_zero_of_ae {𝕂 : Type*} [RCLike 𝕂] (S : Finset ℤ)
    (F G H : ℝ × ℝ → 𝕂) (hz : F =ᵐ[μ2] 0 ∨ G =ᵐ[μ2] 0 ∨ H =ᵐ[μ2] 0) :
    absoluteForm S F G H = 0 := by
  have tile (k : ℤ) (t : Tile) : localForm k t F G H = 0 := by
    have pull (A : ℝ × ℝ → 𝕂) (i : Fin 3) (h : A =ᵐ[μ2] 0) :
        ∀ᵐ x ∂tileVolume k t, A (edgePoint i x) = 0 := by
      apply ae_of_ae_map (p := fun y => A y = 0) (measurable_edgePoint i).aemeasurable
      rw [tileVolume_marginal]
      exact ae_mono Measure.restrict_le_self h
    rw [localForm_eq_tileIntegral]
    apply integral_eq_zero_of_ae
    rcases hz with h | h | h
    · filter_upwards [pull F 0 h] with x hx using by simp [hx]
    · filter_upwards [pull G 1 h] with x hx using by simp [hx]
    · filter_upwards [pull H 2 h] with x hx using by simp [hx]
  simp [absoluteForm, tile]

/-- The full estimate, including zero and infinite input norms. -/
theorem fullHolderEstimate_of_finite : DyadicTriangularHtLpBound := by
  intro p q r hp hq hr hs
  obtain ⟨C, bound⟩ := finiteFullHolderEstimate p q r hp hq hr hs
  refine ⟨max C 1, ?_⟩
  intro 𝕂 _ S F G H
  by_cases f : eLpNorm F (.ofReal p) μ2 = 0
  · rw [absoluteForm_zero_of_ae S F G H (.inl ((eLpNorm_eq_zero_iff (by positivity)).mp f))]
    exact bot_le
  by_cases g : eLpNorm G (.ofReal q) μ2 = 0
  · rw [absoluteForm_zero_of_ae S F G H (.inr (.inl ((eLpNorm_eq_zero_iff (by positivity)).mp g)))]
    exact bot_le
  by_cases h : eLpNorm H (.ofReal r) μ2 = 0
  · rw [absoluteForm_zero_of_ae S F G H (.inr (.inr ((eLpNorm_eq_zero_iff (by positivity)).mp h)))]
    exact bot_le
  by_cases ft : eLpNorm F (.ofReal p) μ2 = ∞
  · simp [ft, ENNReal.mul_top, ENNReal.top_mul, g, h]
  by_cases gt : eLpNorm G (.ofReal q) μ2 = ∞
  · simp [gt, ENNReal.mul_top, ENNReal.top_mul, f, h]
  by_cases ht : eLpNorm H (.ofReal r) μ2 = ∞
  · simp [ht, ENNReal.mul_top, f, g]
  have hC : (C : ℝ≥0∞) ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_max_left C 1
  exact (bound 𝕂 S F G H (lt_top_iff_ne_top.mpr ft) (lt_top_iff_ne_top.mpr gt) (lt_top_iff_ne_top.mpr ht)).trans (by gcongr)

end TimeFrequency.DyadicTriangularHilbert

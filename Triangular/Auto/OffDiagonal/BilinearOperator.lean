module

public import Triangular.Auto.OffDiagonal.FullHolder
public import TauCeti.MeasureTheory.Function.Lp.Dual
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

variable {𝕂 : Type} [RCLike 𝕂] {p q r : ℝ≥0∞}
private abbrev Inputs (𝕂 : Type) [RCLike 𝕂] (p q r : ℝ≥0∞) :=
  Lp 𝕂 p μ2 × Lp 𝕂 q μ2 × Lp 𝕂 r μ2
private abbrev productAt (X : Inputs 𝕂 p q r) (x : ℝ × ℝ × ℝ) : 𝕂 :=
  X.1 (edgePoint 0 x) * X.2.1 (edgePoint 1 x) * X.2.2 (edgePoint 2 x)
private abbrev tileEval (k : ℤ) (t : Tile) (X : Inputs 𝕂 p q r) :=
  localForm k t X.1 X.2.1 X.2.2
private abbrev signedEval (S : Finset ℤ) (c : ℤ → Tile → 𝕂) (X : Inputs 𝕂 p q r) :=
  ∑ k ∈ S, ∑' t, c k t * tileEval k t X

omit [RCLike 𝕂] in
private theorem edge_ae {f g : ℝ × ℝ → 𝕂} (k : ℤ) (t : Tile) (v : Fin 3) (eq : f =ᵐ[μ2] g) :
    (f ∘ edgePoint v) =ᵐ[tileVolume k t] (g ∘ edgePoint v) :=
  ae_eq_comp' (measurable_edgePoint v).aemeasurable eq (Measure.absolutelyContinuous_of_le
    ((tileVolume_marginal k t v).le.trans Measure.restrict_le_self))

private theorem signedEval_linear (hs : p⁻¹+q⁻¹+r⁻¹=1) (S : Finset ℤ) (c : ℤ → Tile → 𝕂)
    (hc : ∀ k ∈ S, ∀ t, ‖c k t‖ₑ ≤ 1) (A B D : Inputs 𝕂 p q r) (u v : 𝕂)
    (eq : ∀ k t, ∀ᵐ x ∂tileVolume k t, productAt D x = u*productAt A x+v*productAt B x) :
    signedEval S c D = u*signedEval S c A+v*signedEval S c B := by
  have localEq k t : tileEval k t D = u*tileEval k t A+v*tileEval k t B := by
    simp only [tileEval,localForm_eq_tileIntegral]
    have inA := (integrable_tileIntegrand k t hs (Lp.memLp A.1) (Lp.memLp A.2.1) (Lp.memLp A.2.2)).const_mul u
    have inB := (integrable_tileIntegrand k t hs (Lp.memLp B.1) (Lp.memLp B.2.1) (Lp.memLp B.2.2)).const_mul v
    rw [← integral_const_mul,← integral_const_mul,← integral_add inA inB]
    apply integral_congr_ae
    filter_upwards [eq k t] with x ex
    simp only [RCLike.real_smul_eq_coe_mul]
    change _ * productAt D x = _
    rw [ex]; dsimp only [productAt]; ring
  have summ k (hk : k ∈ S) (X : Inputs 𝕂 p q r) : Summable fun t => c k t * tileEval k t X := by
    apply Summable.of_norm
    apply tsum_eNorm_ne_top_iff_summable_norm.mp
    have bound := oneScale_holder hs (Lp.memLp X.1) (Lp.memLp X.2.1) (Lp.memLp X.2.2) k
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (Lp.memLp X.1).eLpNorm_ne_top
      (Lp.memLp X.2.1).eLpNorm_ne_top) (Lp.memLp X.2.2).eLpNorm_ne_top)
    exact (tsum_le_tsum fun t => (eNorm_mul _ _).le.trans ((mul_le_mul' (hc k hk t) le_rfl).trans_eq (one_mul _))).trans bound
  simp only [signedEval,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro k hk
  rw [← tsum_mul_left,← tsum_mul_left,← (summ k hk A |>.mul_left u).tsum_add (summ k hk B |>.mul_left v)]
  apply tsum_congr; intro t; rw [localEq]; ring

/-- The signed form is represented by a bounded bilinear operator into the
Hölder dual of the third input space. The integral pairing is bilinear also
over the complex numbers. -/
theorem bilinearHolderEstimate {a b d : ℝ} (ha : 1<a) (hb : 1<b) (hd : 1<d)
    (hs : a⁻¹+b⁻¹+d⁻¹=1) :
    ∃ C : ℝ≥0, ∀ (𝕂 : Type) [RCLike 𝕂] (S : Finset ℤ) (c : ℤ → Tile → 𝕂),
      (∀ k ∈ S, ∀ t, ‖c k t‖ₑ ≤ 1) →
      let p := ENNReal.ofReal a
      let q := ENNReal.ofReal b
      let r := ENNReal.ofReal d
      letI : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr ha.le⟩
      letI : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hb.le⟩
      letI : Fact (1 ≤ r) := ⟨ENNReal.one_le_ofReal.mpr hd.le⟩
      ∀ (z : ℝ≥0∞) [Fact (1 ≤ z)] [z.HolderConjugate r],
      ∃ T : Lp 𝕂 p μ2 →L[𝕂] Lp 𝕂 q μ2 →L[𝕂] Lp 𝕂 z μ2,
        ‖T‖ ≤ C ∧ ∀ F G (H : Lp 𝕂 r μ2),
          ∫ x, T F G x * H x ∂μ2 = ∑ k ∈ S, ∑' t, c k t * localForm k t F G H := by
  obtain ⟨C,bound⟩ := signedHolderEstimate ha hb hd hs
  refine ⟨C,?_⟩
  intro 𝕂 _ S c hc p q r z _ _
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr ha.le⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hb.le⟩
  let : Fact (1 ≤ r) := ⟨ENNReal.one_le_ofReal.mpr hd.le⟩
  let A := Lp 𝕂 p μ2
  let B := Lp 𝕂 q μ2
  let D := Lp 𝕂 r μ2
  let V (F : A) (G : B) (H : D) := signedEval S c (F,G,H)
  have lin := signedEval_linear (holder_exponents_ofReal (by linarith : 0<a) (by linarith : 0<b)
    (by linarith : 0<d) hs) S c hc
  have normV (F : A) (G : B) (H : D) : ‖V F G H‖ ≤ C*‖F‖*‖G‖*‖H‖ := by
    have e := bound 𝕂 S c hc F G H (Lp.memLp F) (Lp.memLp G) (Lp.memLp H)
    change ‖V F G H‖ₑ ≤ ↑C*eLpNorm F p μ2*eLpNorm G q μ2*eLpNorm H r μ2 at e
    simpa only [← Lp.eNorm_def, ENNReal.toReal_mul,ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (by finiteness) e
  have add₀ (F F' : A) (G : B) (H : D) : V (F+F') G H = V F G H+V F' G H := by
    apply (lin (F,G,H) (F',G,H) (F+F',G,H) 1 1 ?_).trans (by simp [V])
    intro k t; filter_upwards [edge_ae k t 0 (Lp.coeFn_add F F')] with x hx
    simp only [Function.comp_apply,Pi.add_apply] at hx
    dsimp only [productAt]; rw [hx]; ring
  have add₁ (F : A) (G G' : B) (H : D) : V F (G+G') H = V F G H+V F G' H := by
    apply (lin (F,G,H) (F,G',H) (F,G+G',H) 1 1 ?_).trans (by simp [V])
    intro k t; filter_upwards [edge_ae k t 1 (Lp.coeFn_add G G')] with x hx
    simp only [Function.comp_apply,Pi.add_apply] at hx
    dsimp only [productAt]; rw [hx]; ring
  have add₂ (F : A) (G : B) (H H' : D) : V F G (H+H') = V F G H+V F G H' := by
    apply (lin (F,G,H) (F,G,H') (F,G,H+H') 1 1 ?_).trans (by simp [V])
    intro k t; filter_upwards [edge_ae k t 2 (Lp.coeFn_add H H')] with x hx
    simp only [Function.comp_apply,Pi.add_apply] at hx
    dsimp only [productAt]; rw [hx]; ring
  have smul₀ (u : 𝕂) (F : A) (G : B) (H : D) : V (u • F) G H = u*V F G H := by
    apply (lin (F,G,H) (F,G,H) (u • F,G,H) u 0 ?_).trans (by simp [V])
    intro k t; filter_upwards [edge_ae k t 0 (Lp.coeFn_smul u F)] with x hx
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hx
    dsimp only [productAt]; rw [hx]; ring
  have smul₁ (u : 𝕂) (F : A) (G : B) (H : D) : V F (u • G) H = u*V F G H := by
    apply (lin (F,G,H) (F,G,H) (F,u • G,H) u 0 ?_).trans (by simp [V])
    intro k t; filter_upwards [edge_ae k t 1 (Lp.coeFn_smul u G)] with x hx
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hx
    dsimp only [productAt]; rw [hx]; ring
  have smul₂ (u : 𝕂) (F : A) (G : B) (H : D) : V F G (u • H) = u*V F G H := by
    apply (lin (F,G,H) (F,G,H) (F,G,u • H) u 0 ?_).trans (by simp [V])
    intro k t; filter_upwards [edge_ae k t 2 (Lp.coeFn_smul u H)] with x hx
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hx
    dsimp only [productAt]; rw [hx]; ring
  let map (F : A) (G : B) : D →ₗ[𝕂] 𝕂 := { toFun := V F G, map_add' := add₂ F G, map_smul' := fun u H => smul₂ u F G H }
  let Λ (F : A) (G : B) := (map F G).mkContinuous ((C:ℝ)*‖F‖*‖G‖) (normV F G)
  let : SigmaFinite μ2 := by unfold μ2 μ1; infer_instance
  have hr : 1 < r := ENNReal.one_lt_ofReal.mpr hd
  let U := Lp.dualEquiv 𝕂 μ2 z r hr ENNReal.ofReal_ne_top
  let T := LinearMap.mk₂ 𝕂 (fun (F : A) (G : B) => U.symm (Λ F G))
    (fun F F' G => by rw [← U.symm.map_add]; congr 1; ext H; exact add₀ F F' G H)
    (fun u F G => by rw [← U.symm.map_smul]; congr 1; ext H; exact smul₀ u F G H)
    (fun F G G' => by rw [← U.symm.map_add]; congr 1; ext H; exact add₁ F G G' H)
    (fun u F G => by rw [← U.symm.map_smul]; congr 1; ext H; exact smul₁ u F G H)
  have bT (F : A) (G : B) : ‖T F G‖ ≤ (C:ℝ)*‖F‖*‖G‖ := by
    change ‖U.symm (Λ F G)‖ ≤ _
    rw [U.symm.norm_map]
    exact (map F G).mkContinuous_norm_le (by positivity) _
  refine ⟨T.mkContinuous₂ C bT, T.mkContinuous₂_norm_le C.coe_nonneg bT,?_⟩
  intro F G H
  exact Lp.integral_dualEquiv_symm_mul hr ENNReal.ofReal_ne_top (Λ F G) H

end TimeFrequency.DyadicTriangularHilbert

module

public import Triangular.Auto.OffDiagonal.MixedDomain
public import Triangular.Auto.OffDiagonal.EnergyConvexity
public import Triangular.Auto.OffDiagonal.ChildEnergy
public import Triangular.Auto.OffDiagonal.FractionalRemainder
import Mathlib.Tactic

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem pd_midpoint {P Q : Matrix ι ι ℝ} (hp : P.PosDef) (hq : Q.PosDef) :
    ((1/2 : ℝ) • (P + Q)).PosDef := (hp.add hq).smul (by norm_num)

private theorem negLogDet_midpoint {P Q : Matrix ι ι ℝ} (hp : P.PosDef) (hq : Q.PosDef) :
    -Real.log (((1/2 : ℝ) • (P+Q)).det) ≤ (-Real.log P.det - Real.log Q.det) / 2 := by
  have h := relativeEntropyTrace_convex_combination_real (A := (1 : Matrix ι ι ℝ)) PosDef.one hp
    (C := 1) PosDef.one hq (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2 : ℝ) • (1 : Matrix ι ι ℝ) + (1/2 : ℝ) • 1 = 1 by module, ← smul_add] at h
  simp only [relativeEntropyTrace, Matrix.one_mul, trace_sub, RCLike.re_to_real,
    hp.trace_cfc_log_eq_log_det, hq.trace_cfc_log_eq_log_det, (pd_midpoint hp hq).trace_cfc_log_eq_log_det] at h
  linarith

omit [Fintype ι] in
private theorem shift_pos {P : Matrix ι ι ℝ} (hp : P.PosSemidef) (hc : (1-P).PosDef)
    {t : ℝ} (ht : t ≤ 1) : (1-t • P).PosDef := by
  have h := hc.add_posSemidef (hp.smul (sub_nonneg.mpr ht))
  convert! h using 1
  module

noncomputable def residualSquare (P U N V : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  let B := V + t • (U * (1 - t • P)⁻¹ * N)
  (Bᵀ * B).trace

theorem intervalIntegrable_residualSquare (P U N V : Matrix ι ι ℝ)
    (hp : P.PosSemidef) (hc : (1-P).PosDef) :
    IntervalIntegrable (residualSquare P U N V) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro t ht
  have hinv : ContinuousAt (fun s : ℝ => (1 - s • P)⁻¹) t :=
    (continuousAt_matrix_inv (1 - t • P)
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (shift_pos hp hc ht.2).det_pos.ne')).comp
        (f := fun s : ℝ => 1 - s • P) (by fun_prop)
  have hB : ContinuousAt (fun s : ℝ => V + s • (U * (1 - s • P)⁻¹ * N)) t := by fun_prop
  exact (continuous_id.matrix_trace.continuousAt.comp (((continuous_id.matrix_transpose).continuousAt.comp hB).mul hB)).continuousWithinAt

theorem integrated_fractional_midpoint (P U N V : Matrix ι ι ℝ)
    (hp : (P+U).PosSemidef) (hm : (P-U).PosSemidef)
    (hcp : (1-(P+U)).PosDef) (hcm : (1-(P-U)).PosDef) :
    (∫ t in (0:ℝ)..1, residualSquare P U N V t) ≤
      ((∫ t in (0:ℝ)..1, fractionalProfile (P+U) (N+V) t) +
        (∫ t in (0:ℝ)..1, fractionalProfile (P-U) (N-V) t)) / 2 -
        ∫ t in (0:ℝ)..1, fractionalProfile P N t := by
  have hP : P.PosSemidef := by
    convert! (hp.add hm).smul (show (0:ℝ) ≤ 1/2 by norm_num) using 1
    module
  have hc : (1-P).PosDef := by
    convert! pd_midpoint hcp hcm using 1
    module
  have hi := (integral_fractionalProfile N hP hc).1
  have hi₁ := (integral_fractionalProfile (N+V) hp hcp).1
  have hi₂ := (integral_fractionalProfile (N-V) hm hcm).1
  let F t := fractionalProfile (P+U) (N+V) t + fractionalProfile (P-U) (N-V) t
  have hF : IntervalIntegrable F volume 0 1 := hi₁.add hi₂
  rw [← intervalIntegral.integral_add hi₁ hi₂]
  change _ ≤ (∫ t in (0:ℝ)..1, F t) / 2 - _
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (hF.div_const 2) hi]
  apply intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_residualSquare P U N V hP hc)
    ((hF.div_const 2).sub hi)
  intro t ht
  have plus : 1 - t • P + (-(t • U)) = 1 - t • (P+U) := by module
  have minus : 1 - t • P - (-(t • U)) = 1 - t • (P-U) := by module
  have leOne {X : Matrix ι ι ℝ} (hx : X.PosSemidef) : 1-t • X ≤ 1 :=
    sub_le_self _ (hx.smul ht.1).nonneg
  have h := trace_fractional_midpoint_remainder (1-t • P) (-(t • U)) N V (shift_pos hP hc ht.2)
    (plus ▸ shift_pos hp hcp ht.2) (minus ▸ shift_pos hm hcm ht.2) (plus ▸ leOne hp) (minus ▸ leOne hm)
  simpa only [residualSquare, F, fractionalProfile, plus, minus, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.mul_assoc, sub_neg_eq_add] using h

private noncomputable def domainEnergy (δ : ℝ) (P G N : Matrix ι ι ℝ) : ℝ :=
  (cfc (entropyEnergy δ) G).trace - δ * Real.log (1-P).det + ∫ t in (0:ℝ)..1, fractionalProfile P N t

private theorem domainEnergy_gap (δ : ℝ) (hδ : 0 < δ) (P G N U T V : Matrix ι ι ℝ)
    (hp : (P+U).PosSemidef) (hm : (P-U).PosSemidef)
    (hcp : (1-(P+U)).PosDef) (hcm : (1-(P-U)).PosDef)
    (hgp : (G+T).PosSemidef) (hgm : (G-T).PosSemidef) :
    (∫ t in (0:ℝ)..1, residualSquare P U N V t) ≤
      (domainEnergy δ (P+U) (G+T) (N+V) + domainEnergy δ (P-U) (G-T) (N-V)) / 2 -
      domainEnergy δ P G N := by
  have hi := integrated_fractional_midpoint P U N V hp hm hcp hcm
  have hg := (convexOn_trace_entropyEnergy hδ).2 hgp hgm (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have eg : (1/2 : ℝ) • (G+T) + (1/2 : ℝ) • (G-T) = G := by module
  simp only [eg, smul_eq_mul] at hg
  have hl := negLogDet_midpoint hcp hcm
  rw [show (1/2 : ℝ) • ((1-(P+U))+(1-(P-U))) = 1-P by module] at hl
  have hw := mul_le_mul_of_nonneg_left hl hδ.le
  unfold domainEnergy
  linarith

/-- The relative entropy gap on four dyadic children bounds the integrated
squared residual at their common vertex (the article's relative entropy gap lemma). -/
theorem mixedEnergy_residual_gap (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hX : ∀ a b, (1 - childRangeGram d a b J).PosDef) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    let E := fun a b => mixedEnergy δ (childRangeGram d a b J) (childRangeGram d a (xor a b) L)
    (∫ t in (0:ℝ)..1, residualSquare (Jᵀ*J) (Jᵀ*D*J) (Jᵀ*L) (Jᵀ*D*L) t) ≤
      (E false false + E false true + E true false + E true true) / 4 -
      mixedEnergy δ (J*Jᵀ) (L*Lᵀ) := by
  intro D E
  let C := halfMultiplier d
  let c a := mixedEnergy δ ((C a * J) * (C a * J)ᵀ) ((C a * L) * (C a * L)ᵀ)
  have cap (a) : (1-(C a * J) * (C a * J)ᵀ).PosDef := by
    rw [← childRangeGram_avg d a false J]
    convert! pd_midpoint (hX a false) (hX a (!false)) using 1
    module
  have pos (a) := posDef_one_sub_transpose_mul (C a * J) (cap a)
  have ps (a) (A : Matrix (SignedIndex d) (SignedIndex d) ℝ) : ((C a * A)ᵀ * (C a * A)).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (C a * A)
  have cp (A B : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
      (C false * A)ᵀ * (C false * B) = Aᵀ * B + Aᵀ * D * B := by
    simpa [C,D,haarSign] using halfMultiplier_gram_product d false A B
  have cm (A B : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
      (C true * A)ᵀ * (C true * B) = Aᵀ * B - Aᵀ * D * B := by
    simpa [C,D,haarSign,sub_eq_add_neg] using halfMultiplier_gram_product d true A B
  have base : (1 - Jᵀ*J).PosDef := by
    have h := pd_midpoint (pos false) (pos true)
    rw [cp, cm] at h
    convert! h using 1
    module
  have parent : (1-J*Jᵀ).PosDef := by
    simpa using posDef_one_sub_transpose_mul Jᵀ (by simpa using base)
  have hp := pos false
  have hm := pos true
  rw [cp] at hp
  rw [cm] at hm
  have gap := domainEnergy_gap δ hδ (Jᵀ*J) (Lᵀ*L) (Jᵀ*L) (Jᵀ*D*J) (Lᵀ*D*L) (Jᵀ*D*L)
    (cp J J ▸ ps false J) (cm J J ▸ ps true J) hp hm (cp L L ▸ ps false L) (cm L L ▸ ps true L)
  have dom (A B : Matrix (SignedIndex d) (SignedIndex d) ℝ) (hc : (1-A*Aᵀ).PosDef) :
      mixedEnergy δ (A*Aᵀ) (B*Bᵀ) = domainEnergy δ (Aᵀ*A) (Bᵀ*B) (Aᵀ*B) := mixedEnergy_domain δ A B hc
  have dc (a) := dom (C a * J) (C a * L) (cap a)
  have jensen (a) : c a ≤ (E a false + E a true) / 2 := mixedEnergy_conditional d a J L hδ (hX a)
  have p := dc false
  have m := dc true
  change c false = _ at p
  change c true = _ at m
  simp only [cp] at p
  simp only [cm] at m
  rw [← p, ← m, ← dom J L parent] at gap
  linarith [jensen false, jensen true]

end TimeFrequency.DyadicTriangularHilbert

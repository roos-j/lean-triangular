module

public import Triangular.Auto.OffDiagonal.RelativeEntropyConvex
public import Triangular.Auto.OffDiagonal.TraceEnergies
public import Triangular.Auto.OffDiagonal.ChildGram
import Mathlib.Tactic

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mixed energy on the two range Gram matrices in the relative entropy gap. -/
noncomputable def mixedEnergy (δ : ℝ) (X Y : Matrix ι ι ℝ) : ℝ :=
  (cfc (entropyEnergy δ) Y).trace - ((Y + δ • 1) * cfc Real.log (1 - X)).trace

theorem trace_entropyEnergy_eq {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    let S := Y + δ • 1
    (cfc (entropyEnergy δ) Y).trace = (S * cfc Real.log S).trace - Real.log δ * S.trace - Y.trace := by
  intro S
  let u := fun x : ℝ => x + δ
  have hc (f : ℝ → ℝ) := Y.finite_real_spectrum.continuousOn f
  have hS : cfc u Y = S := by
    rw [show u = fun x : ℝ => id x + δ from rfl, cfc_add_const δ id Y (hc _) hY.isHermitian.isSelfAdjoint,
      cfc_id ℝ Y hY.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have he : cfc (entropyEnergy δ) Y =
      cfc (fun x => (u x * Real.log (u x) - Real.log δ * u x) - x) Y := by
    apply cfc_congr
    intro x hx
    have hx' : 0 ≤ x := (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hY).2 hx
    have pos : 0 < x + δ := by linarith
    have ratio : 1 + x / δ = (x + δ) / δ := by field_simp; ring
    simp only [entropyEnergy, u, ratio, Real.log_div pos.ne' hδ.ne']
    ring
  rw [he, cfc_sub _ _ Y (hc _) (hc _), cfc_sub _ _ Y (hc _) (hc _), cfc_mul u _ Y (hc _) (hc _), cfc_const_mul _ u Y (hc _),
    cfc_id' ℝ Y hY.isHermitian.isSelfAdjoint,
    cfc_comp' Real.log u Y ((Y.finite_real_spectrum.image u).continuousOn _) (hc _)
      hY.isHermitian.isSelfAdjoint, hS]
  simp [trace_sub, trace_smul]

theorem mixedEnergy_eq_relativeEntropyTrace {δ : ℝ} (hδ : 0 < δ)
    (X Y : Matrix ι ι ℝ) (hY : Y.PosSemidef) :
    let S := Y + δ • 1
    mixedEnergy δ X Y = relativeEntropyTrace S (1 - X) - Real.log δ * S.trace - Y.trace := by
  simp only [mixedEnergy, trace_entropyEnergy_eq hY hδ, relativeEntropyTrace, Matrix.mul_sub,
    trace_sub, RCLike.re_to_real]
  ring

/-- Midpoint Jensen for the mixed energy, with its affine trace terms retained. -/
theorem mixedEnergy_midpoint {δ : ℝ} (hδ : 0 < δ) {X Y X' Y' : Matrix ι ι ℝ}
    (hX : (1 - X).PosDef) (hX' : (1 - X').PosDef)
    (hY : Y.PosSemidef) (hY' : Y'.PosSemidef) :
    mixedEnergy δ ((1/2 : ℝ) • (X + X')) ((1/2 : ℝ) • (Y + Y')) ≤
      (mixedEnergy δ X Y + mixedEnergy δ X' Y') / 2 := by
  have half : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have ps := (hY.add hY').smul half
  have h := relativeEntropyTrace_convex_combination_real
    (PosDef.posSemidef_add hY (PosDef.one.smul hδ)) hX (PosDef.posSemidef_add hY' (PosDef.one.smul hδ)) hX'
    half half (by norm_num)
  have hS : (1/2 : ℝ) • (Y + δ • 1) + (1/2 : ℝ) • (Y' + δ • 1) =
      (1/2 : ℝ) • (Y + Y') + δ • 1 := by module
  have hH : (1/2 : ℝ) • (1 - X) + (1/2 : ℝ) • (1 - X') = 1 - (1/2 : ℝ) • (X + X') := by module
  rw [hS, hH] at h
  simp only [mixedEnergy_eq_relativeEntropyTrace hδ _ _ ps,
    mixedEnergy_eq_relativeEntropyTrace hδ _ _ hY, mixedEnergy_eq_relativeEntropyTrace hδ _ _ hY',
    trace_add, trace_smul, smul_eq_mul]
  linarith

/-- Range Gram at one vertex of a dyadic child, extended by zero to the parent. -/
noncomputable def childRangeGram (d : ℕ) (a b : Bool) (W : Matrix (SignedIndex d) (SignedIndex d) ℝ) :=
  let V := halfMultiplier d a * W * halfMultiplier d b
  V * Vᵀ

theorem childRangeGram_avg (d : ℕ) (a b : Bool) (W : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
    let C := halfMultiplier d a
    (1/2 : ℝ) • (childRangeGram d a b W + childRangeGram d a (!b) W) = (C * W) * (C * W)ᵀ := by
  intro C
  rw [show childRangeGram d a b W + childRangeGram d a (!b) W = _ from childEdge_gram_sum d a b W,
    smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  simp [C, Matrix.transpose_mul, Matrix.mul_assoc, halfMultiplier_transpose]

/-- Conditioning on the central half gives Jensen's inequality for the actual
mixed energy of the two incident edges. -/
theorem mixedEnergy_conditional (d : ℕ) (a : Bool)
    (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ b, (1 - childRangeGram d a b J).PosDef) :
    let C := halfMultiplier d a
    let e := fun b => mixedEnergy δ (childRangeGram d a b J) (childRangeGram d a (xor a b) L)
    mixedEnergy δ ((C * J) * (C * J)ᵀ) ((C * L) * (C * L)ᵀ) ≤ (e false + e true) / 2 := by
  intro C e
  have ps (b) : (childRangeGram d a b L).PosSemidef := by
    simpa only [childRangeGram, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (halfMultiplier d a * L * halfMultiplier d b)
  have h := mixedEnergy_midpoint hδ (hX false) (hX true) (ps (xor a false)) (ps (xor a true))
  have pair : xor a true = !(xor a false) := by cases a <;> rfl
  rw [pair, ← Bool.not_false, childRangeGram_avg d a false J, childRangeGram_avg d a (xor a false) L] at h
  simpa only [e, pair, Bool.not_false] using h

end TimeFrequency.DyadicTriangularHilbert

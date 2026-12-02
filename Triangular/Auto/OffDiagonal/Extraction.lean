module

public import Triangular.Auto.OffDiagonal.RelativeGap
public import Triangular.Auto.OffDiagonal.MatrixPolynomialEndpoint
public import Triangular.Auto.OffDiagonal.GramContraction
import Mathlib.Tactic

public section

open Matrix Polynomial MeasureTheory Set
open scoped MatrixOrder Polynomial

namespace TimeFrequency.DyadicTriangularHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def residualPolynomial (P U N V : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ[X]
  | 0 => V.map C
  | n+1 => residualPolynomial P U N V n + (U * P^n * N).map (fun x => C x * X^(n+1))

private theorem residualPolynomial_degree (P U N V : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    ((residualPolynomial P U N V n) i j).natDegree ≤ n := by
  induction n with
  | zero => simp [residualPolynomial]
  | succ n ih =>
    apply natDegree_add_le_of_degree_le (ih.trans (Nat.le_succ n))
    exact (natDegree_mul_le (p := C _) (q := X ^ (n+1))).trans (by simp)

private theorem residualPolynomial_zero (P U N V : Matrix ι ι ℝ) (n : ℕ) :
    (residualPolynomial P U N V n).map (eval 0) = V := by
  induction n with
  | zero => ext i j; simp [residualPolynomial]
  | succ n ih =>
    ext i j
    simpa [residualPolynomial] using congrArg (fun M : Matrix ι ι ℝ => M i j) ih

private noncomputable def tailWeight (n : ℕ) (t x : ℝ) : ℝ := t^(n+1) * x^n / (1-t*x)

private theorem tailWeight_bounds (n : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1/16) :
    0 ≤ tailWeight n t x ∧ tailWeight n t x ≤ 2*(1/16:ℝ)^n := by
  have ht₁ := ht.1
  have htx := mul_le_mul_of_nonneg_right ht.2 hx
  have hp : 0 < 1-t*x := by linarith
  constructor
  · dsimp [tailWeight]; positivity
  · apply (div_le_iff₀ hp).mpr
    have hn := mul_le_mul (pow_le_one₀ (n := n+1) ht.1 ht.2) (pow_le_pow_left₀ hx hx' n)
      (pow_nonneg hx _) zero_le_one
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2*(t*x) by linarith) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/16) n)]

private theorem residualPolynomial_remainder (P U N V : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hcap : ∀ x ∈ spectrum ℝ P, x ≤ 1/16) {t : ℝ} (ht : t ∈ Icc 0 1) (n : ℕ) :
    (residualPolynomial P U N V n).map (eval t) + U * cfc (tailWeight n t) P * N =
      V + t • (U * (1 - t • P)⁻¹ * N) := by
  have hc (f : ℝ → ℝ) := P.finite_real_spectrum.continuousOn f
  have denom {x} (hx : x ∈ spectrum ℝ P) : 0 < 1 - t*x := by
    have h₀ : 0 ≤ x := (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hP).2 hx
    linarith [hcap x hx, mul_le_mul_of_nonneg_right ht.2 h₀]
  induction n with
  | zero =>
    have h := cfc_inv (fun x => 1-t*x) P (fun x hx => (denom hx).ne') (hc _) hP.1.isSelfAdjoint
    rw [hP.1.cfc_one_sub_mul, ← nonsing_inv_eq_ringInverse] at h
    have w : tailWeight 0 t = fun x => t * (1-t*x)⁻¹ := by funext x; simp [tailWeight, div_eq_mul_inv]
    rw [w, cfc_const_mul _ _ P (hc _), h, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    simp [residualPolynomial]
  | succ n ih =>
    have w : cfc (tailWeight n t) P = t^(n+1) • P^n + cfc (tailWeight (n+1) t) P := by
      rw [← cfc_pow_id (R := ℝ) P n hP.1.isSelfAdjoint, ← cfc_const_mul _ _ P (hc _),
        ← cfc_add P _ _ (hc _) (hc _)]
      apply cfc_congr
      intro x hx
      change t^(n+1) * x^n / (1-t*x) =
        t^(n+1) * x^n + t^(n+1+1) * x^(n+1) / (1-t*x)
      field_simp [(denom hx).ne']
      ring
    have ep : (residualPolynomial P U N V (n+1)).map (eval t) =
        (residualPolynomial P U N V n).map (eval t) + t^(n+1) • (U * P^n * N) := by
      ext i j
      simp only [residualPolynomial, Matrix.map_apply, Matrix.add_apply, eval_add, eval_mul, eval_C,
        eval_pow, eval_X, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [w, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at ih
    rw [ep, add_assoc]
    exact ih

private theorem residual_tail_le (P U N : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hcap : ∀ x ∈ spectrum ℝ P, x ≤ 1/16) (hN : N*Nᵀ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) (n : ℕ) :
    let B := cfc (tailWeight n t) P
    ((U * B * N)ᵀ * (U * B * N)).trace ≤ (2*(1/16:ℝ)^n)^2 * (Uᵀ*U).trace := by
  intro B
  have herm : B.IsHermitian := cfc_predicate (tailWeight n t) P
  have bound : B * Bᵀ ≤ (2*(1/16:ℝ)^n)^2 • 1 := by
    rw [show Bᵀ = B from herm.eq]
    dsimp only [B]
    rw [← cfc_mul _ _ P (P.finite_real_spectrum.continuousOn _) (P.finite_real_spectrum.continuousOn _),
      ← Algebra.algebraMap_eq_smul_one]
    apply cfc_le_algebraMap _ _ _ _ (P.finite_real_spectrum.continuousOn _) hP.1.isSelfAdjoint
    intro x hx
    have h := tailWeight_bounds n ht ((posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hP).2 hx)
      (hcap x hx)
    nlinarith [mul_self_le_mul_self h.1 h.2]
  have first := trace_gram_mul_le (U * B) N (c := 1) (by simpa using hN)
  rw [one_mul] at first
  exact first.trans (trace_gram_mul_le U B bound)

/-- Extract the constant matrix from an integrated squared resolvent profile.
The constant is uniform in the dimension. -/
theorem residualSquare_extraction (P U N V : Matrix ι ι ℝ) (hP : P.PosSemidef)
    (hp : P ≤ (1/16 : ℝ) • 1) (hN : N*Nᵀ ≤ 1) (n : ℕ) :
    (Vᵀ*V).trace ≤ ((n:ℝ)+1)^2 *
      (2 * (∫ t in (0:ℝ)..1, residualSquare P U N V t) +
        8 * ((1/16:ℝ)^n)^2 * (Uᵀ*U).trace) := by
  let p := residualPolynomial P U N V n
  let Q (t : ℝ) := p.map (eval t)
  let H (t : ℝ) := V + t • (U * (1 - t • P)⁻¹ * N)
  let K := (2 * (1/16:ℝ)^n)^2 * (Uᵀ*U).trace
  have cap : ∀ x ∈ spectrum ℝ P, x ≤ 1/16 := by
    apply (cfc_le_algebraMap_iff (fun x : ℝ => x) _ P (P.finite_real_spectrum.continuousOn _)
      hP.1.isSelfAdjoint).mp
    rwa [cfc_id' ℝ P hP.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hc : (1-P).PosDef := by
    have h₁ := (PosDef.one (n := ι) (R := ℝ)).smul (show (0:ℝ) < 1-(1/16) by norm_num)
    convert! h₁.add_posSemidef (le_iff.mp hp) using 1
    module
  have hHi := intervalIntegrable_residualSquare P U N V hP hc
  have hQc : Continuous Q := continuous_matrix fun i j => (p i j).continuous
  have hQi : IntervalIntegrable (fun t => ((Q t)ᵀ * Q t).trace) volume 0 1 :=
    (hQc.matrix_transpose.mul hQc).matrix_trace.intervalIntegrable ..
  have bound := trace_eval_zero_le_integral n p (residualPolynomial_degree P U N V n)
  change ((Q 0)ᵀ * Q 0).trace ≤ ((n:ℝ)+1)^2 * ∫ t in (0:ℝ)..1, ((Q t)ᵀ * Q t).trace at bound
  rw [show Q 0 = V from residualPolynomial_zero P U N V n] at bound
  apply bound.trans (mul_le_mul_of_nonneg_left _ (sq_nonneg _))
  have hsum := (hHi.const_mul 2).add (intervalIntegrable_const (a := (0:ℝ)) (b := 1) (c := 2*K))
  have hb := intervalIntegral.integral_mono_on zero_le_one hQi hsum (fun t ht => by
    let B := U * cfc (tailWeight n t) P * N
    have htail := residual_tail_le P U N hP cap hN ht n
    have eq : Q t + B = H t := residualPolynomial_remainder P U N V hP cap ht n
    have step := trace_gram_sub_le (H t) B
    rw [show H t - B = Q t by rw [← eq, add_sub_cancel_right]] at step
    change ((Q t)ᵀ * Q t).trace ≤ 2 * ((H t)ᵀ * H t).trace + 2*K
    change (Bᵀ*B).trace ≤ K at htail
    linarith)
  change _ ≤ ∫ t in (0:ℝ)..1, 2 * residualSquare P U N V t + 2*K at hb
  rw [intervalIntegral.integral_add (hHi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hb
  simp only [sub_zero, one_smul] at hb
  dsimp [K] at hb
  linarith

/-- Extraction at zero for the signed mixed product on a dyadic square. -/
theorem mixedEnergy_extraction (d n : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hX : ∀ a b, (1 - childRangeGram d a b J).PosDef)
    (hJ : Jᵀ*J ≤ (1/16 : ℝ) • 1) (hN : (Jᵀ*L)*(Jᵀ*L)ᵀ ≤ 1) :
    let D := diagonal (fun i : SignedIndex d => haarSign i.1)
    let V := Jᵀ*D*L
    let U := Jᵀ*D*J
    let E := fun a b => mixedEnergy δ (childRangeGram d a b J) (childRangeGram d a (xor a b) L)
    let gap := (E false false + E false true + E true false + E true true) / 4 -
      mixedEnergy δ (J*Jᵀ) (L*Lᵀ)
    (Vᵀ*V).trace ≤ ((n:ℝ)+1)^2 * (2*gap + 8*((1/16:ℝ)^n)^2*(Uᵀ*U).trace) := by
  intro D V U E gap
  have ps : (Jᵀ*J).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self J
  apply (residualSquare_extraction (Jᵀ*J) U (Jᵀ*L) V ps hJ hN n).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (mixedEnergy_residual_gap d J L hδ hX) (by norm_num)

end TimeFrequency.DyadicTriangularHilbert

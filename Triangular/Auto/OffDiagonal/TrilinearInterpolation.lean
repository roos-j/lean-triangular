module

public import Triangular.Auto.OffDiagonal.AmplitudeKernel
public import Triangular.Auto.OffDiagonal.AmplitudeLevels
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic

@[expose] public section

open Finset Real
noncomputable section

namespace Real

universe u v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A restricted estimate with arbitrary heights on three sets of atoms. -/
def TrilinearRestrictedBound (μ : ι → ℝ)
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] E) (C a b c : ℝ) : Prop :=
  ∀ (s t u : Finset ι) (f g h : ι → ℝ) (A B D : ℝ),
    0 < A → 0 < B → 0 < D →
    (∀ i, |f i| ≤ if i ∈ s then A else 0) →
    (∀ j, |g j| ≤ if j ∈ t then B else 0) →
    (∀ k, |h k| ≤ if k ∈ u then D else 0) →
    ‖T f g h‖ ≤ C * A * B * D * (∑ i ∈ s, μ i)^a * (∑ j ∈ t, μ j)^b * (∑ k ∈ u, μ k)^c

omit [Fintype ι] in
/-- Trilinearity supplies arbitrary positive heights from estimates at unit height. -/
theorem TrilinearRestrictedBound.of_unit {μ : ι → ℝ}
    {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] E} {C a b c : ℝ}
    (H : ∀ (s t u : Finset ι) (f g h : ι → ℝ),
      (∀ i, |f i| ≤ if i ∈ s then 1 else 0) →
      (∀ j, |g j| ≤ if j ∈ t then 1 else 0) →
      (∀ k, |h k| ≤ if k ∈ u then 1 else 0) →
      ‖T f g h‖ ≤ C * (∑ i ∈ s, μ i)^a * (∑ j ∈ t, μ j)^b * (∑ k ∈ u, μ k)^c) :
    TrilinearRestrictedBound μ T C a b c := by
  intro s t u f g h A B D hA hB hD hf hg hh
  have normalize (s : Finset ι) (f : ι → ℝ) (A : ℝ) (hA : 0 < A)
      (hf : ∀ i, |f i| ≤ if i ∈ s then A else 0) (i : ι) :
      |(A⁻¹ • f) i| ≤ if i ∈ s then 1 else 0 := by
    have hi := hf i
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hA)]
    by_cases hi' : i ∈ s <;> simpa [hi',inv_mul_le_iff₀ hA] using hi
  have h' := H s t u _ _ _ (normalize _ _ _ hA hf) (normalize _ _ _ hB hg) (normalize _ _ _ hD hh)
  simp only [map_smul,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),
    abs_of_pos (inv_pos.mpr hB),abs_of_pos (inv_pos.mpr hD)] at h'
  field_simp [hA,hB,hD] at h'
  linarith only [h']

private def offset (θ : ℝ) (n m : ℤ) := if n ≤ m then θ else -θ

private theorem offset_mul_sub (θ : ℝ) (n m : ℤ) :
    offset θ n m * ((m:ℝ)-n) = θ * |(n:ℝ)-m| := by
  by_cases h : n ≤ m
  · have h' : (n:ℝ) ≤ m := by exact_mod_cast h
    simp [offset,h,abs_of_nonpos (sub_nonpos.mpr h')]
  · have h' : (m:ℝ) ≤ n := by exact_mod_cast (le_of_not_ge h)
    simp [offset,h,abs_of_nonneg (sub_nonneg.mpr h')]; ring

/-- Estimate for one triple of amplitude levels. The four choices of perturbed
exponents give a summable decay in both differences of levels. -/
private theorem amplitude_term {a b c θ C X Y Z : ℝ} (ha : 2*θ < a) (hb : θ < b) (hc : θ < c)
    (hθ : 0 < θ) (habc : a+b+c=1) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (n m k : ℤ) :
    let r := offset θ n m
    let t := offset θ n k
    C * exp (a*(n+1)) * exp (b*(m+1)) * exp (c*(k+1)) *
      X^(a-r-t) * Y^(b+r) * Z^(c+t) ≤
    C * exp 1 * (exp (-θ*|(n:ℝ)-m| - θ*|(n:ℝ)-k|) *
      (exp (n:ℝ)*X + exp (m:ℝ)*Y + exp (k:ℝ)*Z)) := by
  intro r t
  have rb : -θ ≤ r ∧ r ≤ θ := by dsimp [r,offset]; split <;> constructor <;> linarith
  have tb : -θ ≤ t ∧ t ≤ θ := by dsimp [t,offset]; split <;> constructor <;> linarith
  let A := exp (n:ℝ)*X
  let B := exp (m:ℝ)*Y
  let D := exp (k:ℝ)*Z
  have hA : 0 ≤ A := mul_nonneg (exp_pos _).le hX
  have hB : 0 ≤ B := mul_nonneg (exp_pos _).le hY
  have hD : 0 ≤ D := mul_nonneg (exp_pos _).le hZ
  have hg := geom_mean_le_arith_mean3_weighted (w₁ := a-r-t) (w₂ := b+r) (w₃ := c+t)
    (by linarith) (by linarith) (by linarith) hA hB hD (by linarith)
  have hg' : A^(a-r-t)*B^(b+r)*D^(c+t) ≤ A+B+D := by
    refine hg.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact mul_le_of_le_one_left hA (by linarith)
    · exact mul_le_of_le_one_left hB (by linarith)
    · exact mul_le_of_le_one_left hD (by linarith)
  let z := -θ*|(n:ℝ)-m| - θ*|(n:ℝ)-k|
  have he : a*(n+1) + b*(m+1) + c*(k+1) =
      1 + z + n*(a-r-t) + m*(b+r) + k*(c+t) := by
    dsimp [z]
    have hr := offset_mul_sub θ n m
    have ht := offset_mul_sub θ n k
    change r * _ = _ at hr
    change t * _ = _ at ht
    linarith only [habc,hr,ht]
  calc
    _ = C * exp 1 * (exp z * (A^(a-r-t)*B^(b+r)*D^(c+t))) := by
      simp only [A,B,D,mul_rpow (exp_pos _).le hX,mul_rpow (exp_pos _).le hY,
        mul_rpow (exp_pos _).le hZ, ← exp_mul]
      have h := congrArg exp he
      simp only [exp_add] at h
      linear_combination (norm := ring_nf) C*X^(a-r-t)*Y^(b+r)*Z^(c+t)*h
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg' (exp_pos _).le)
      (mul_nonneg hC (exp_pos _).le)

open AmplitudeLevels

/-- Uniform restricted estimates at four neighboring Hölder triples imply a
strong estimate for inputs in the three unit balls of finite weighted sequence spaces. -/
theorem trilinear_interpolation_unit {a b c θ : ℝ} (ha : 2*θ < a) (hb : θ < b) (hc : θ < c)
    (hθ : 0 < θ) (habc : a+b+c=1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (E : Type v)
      [SeminormedAddCommGroup E] [NormedSpace ℝ E] (μ : ι → ℝ) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] E)
      (C : ℝ), (∀ i, 0 ≤ μ i) → 0 ≤ C →
      (∀ r ∈ ({θ,-θ} : Finset ℝ), ∀ t ∈ ({θ,-θ} : Finset ℝ),
        TrilinearRestrictedBound μ T C (a-r-t) (b+r) (c+t)) →
      ∀ (f g h : ι → ℝ), (∑ i, μ i * |f i|^a⁻¹) ≤ 1 → (∑ i, μ i * |g i|^b⁻¹) ≤ 1 →
        (∑ i, μ i * |h i|^c⁻¹) ≤ 1 → ‖T f g h‖ ≤ C*K := by
  obtain ⟨K,hK,hkern⟩ := exists_amplitude_kernel_bound hθ
  refine ⟨exp 1 * (3*K), by positivity, fun ι _ _ E _ _ μ T C hμ hC hr f g h hf hg hh => ?_⟩
  let mass (s : Finset ι) := ∑ i ∈ s, μ i
  have hm (s : Finset ι) : 0 ≤ mass s := sum_nonneg fun i _ => hμ i
  let energy (α : ℝ) (v : ι → ℝ) (n : ℤ) := exp (n:ℝ) * mass (band α v n)
  have en (α v n) : 0 ≤ energy α v n := mul_nonneg (exp_pos _).le (hm _)
  have mem (n m : ℤ) : offset θ n m ∈ ({θ,-θ} : Finset ℝ) := by
    unfold offset; split <;> simp
  let W (n m k : ℤ) := exp (-θ * |(n:ℝ)-m| - θ * |(n:ℝ)-k|) *
    (energy a f n + energy b g m + energy c h k)
  have point (n m k : ℤ) : ‖T (piece a f n) (piece b g m) (piece c h k)‖ ≤ C*exp 1*W n m k := by
    apply (hr _ (mem n m) _ (mem n k) _ _ _ _ _ _ _ _ _
      (exp_pos _) (exp_pos _) (exp_pos _) (abs_piece_le f (by linarith) n) (abs_piece_le g (by linarith) m)
      (abs_piece_le h (by linarith) k)).trans
    exact amplitude_term ha hb hc hθ habc hC (hm _) (hm _) (hm _) n m k
  have bound := hkern (levels a f) (levels b g) (levels c h) _ _ _
    (en a f) (en b g) (en c h)
  have ef := (sum_exp_mul_mass_le f (show 0 < a by linarith) μ hμ).trans hf
  have eg := (sum_exp_mul_mass_le g (show 0 < b by linarith) μ hμ).trans hg
  have eh := (sum_exp_mul_mass_le h (show 0 < c by linarith) μ hμ).trans hh
  change (∑ n ∈ levels a f, energy a f n) ≤ 1 at ef
  change (∑ m ∈ levels b g, energy b g m) ≤ 1 at eg
  change (∑ k ∈ levels c h, energy c h k) ≤ 1 at eh
  calc
    _ = ‖∑ n ∈ levels a f, ∑ m ∈ levels b g, ∑ k ∈ levels c h,
          T (piece a f n) (piece b g m) (piece c h k)‖ := by
      simp only [← map_sum, ← LinearMap.sum_apply, sum_piece]
    _ ≤ ∑ n ∈ levels a f, ∑ m ∈ levels b g, ∑ k ∈ levels c h,
          ‖T (piece a f n) (piece b g m) (piece c h k)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_sum_le _ _)
    _ ≤ ∑ n ∈ levels a f, ∑ m ∈ levels b g, ∑ k ∈ levels c h, C*exp 1*W n m k :=
      sum_le_sum fun n _ => sum_le_sum fun m _ => sum_le_sum fun k _ => point n m k
    _ = C*exp 1*(∑ n ∈ levels a f, ∑ m ∈ levels b g, ∑ k ∈ levels c h, W n m k) := by
      simp only [mul_sum]
    _ ≤ C*exp 1*(K*(1+1+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ef eg) eh) hK)
    _ = _ := by ring

/-- The finite weighted `L^(1/a)` norm, parametrized by reciprocal exponent. -/
def atomicLpNorm (a : ℝ) (μ f : ι → ℝ) : ℝ := (∑ i, μ i * |f i|^a⁻¹)^a

omit [DecidableEq ι] in
private theorem normalized_power_sum_le {a : ℝ} (ha : 0 < a) (μ f : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {d : ℝ} (hd : 0 < d) (hd' : atomicLpNorm a μ f ≤ d) :
    (∑ i, μ i * |(d⁻¹ • f) i|^a⁻¹) ≤ 1 := by
  have mass : 0 ≤ ∑ i, μ i * |f i|^a⁻¹ := sum_nonneg fun i _ => by positivity [hμ i]
  have h := rpow_le_rpow (rpow_nonneg mass a) hd' (inv_pos.mpr ha).le
  rw [rpow_rpow_inv mass ha.ne'] at h
  calc
    _ = (d^a⁻¹)⁻¹ * ∑ i, μ i * |f i|^a⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hd),
        mul_rpow (inv_pos.mpr hd).le (abs_nonneg _),inv_rpow hd.le]
      ring
    _ ≤ (d^a⁻¹)⁻¹ * d^a⁻¹ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := inv_mul_cancel₀ (rpow_pos_of_pos hd _).ne'

/-- Finite atomic trilinear restricted-to-strong interpolation in the open Hölder
simplex. The constant is uniform in the atom weights, dimensions and target space. -/
theorem trilinear_restricted_to_strong {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a+b+c=1) :
    ∃ θ K : ℝ, 0 < θ ∧ 2*θ < a ∧ θ < b ∧ θ < c ∧ 0 ≤ K ∧
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (E : Type v) [SeminormedAddCommGroup E]
        [NormedSpace ℝ E] (μ : ι → ℝ) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] E)
        (C : ℝ), (∀ i, 0 ≤ μ i) → 0 ≤ C →
        (∀ r ∈ ({θ,-θ} : Finset ℝ), ∀ t ∈ ({θ,-θ} : Finset ℝ),
          TrilinearRestrictedBound μ T C (a-r-t) (b+r) (c+t)) →
        ∀ f g h, ‖T f g h‖ ≤ C*K * atomicLpNorm a μ f * atomicLpNorm b μ g * atomicLpNorm c μ h := by
  let θ := min a (min b c) / 4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have bounds : 2*θ < a ∧ θ < b ∧ θ < c := by
    dsimp [θ]; have h := min_le_left a (min b c)
    have h' := min_le_right a (min b c)
    have h₂ := min_le_left b c
    have h₃ := min_le_right b c
    constructor <;> first | linarith | constructor <;> linarith
  obtain ⟨K,hK,H⟩ := trilinear_interpolation_unit.{u,v} bounds.1 bounds.2.1 bounds.2.2 hθ habc
  refine ⟨θ,K,hθ,bounds.1,bounds.2.1,bounds.2.2,hK,fun ι _ _ E _ _ μ T C hμ hC hR f g h => ?_⟩
  let A := atomicLpNorm a μ f
  let B := atomicLpNorm b μ g
  let D := atomicLpNorm c μ h
  have nn (α : ℝ) (v : ι → ℝ) : 0 ≤ atomicLpNorm α μ v :=
    rpow_nonneg (sum_nonneg fun i _ => by positivity [hμ i]) _
  have bound (δ : ℝ) (hδ : 0 < δ) : ‖T f g h‖ ≤ C*K * (A+δ) * (B+δ) * (D+δ) := by
    have p : 0 < A+δ := add_pos_of_nonneg_of_pos (nn _ _) hδ
    have q : 0 < B+δ := add_pos_of_nonneg_of_pos (nn _ _) hδ
    have r : 0 < D+δ := add_pos_of_nonneg_of_pos (nn _ _) hδ
    have H' := H ι E μ T C hμ hC hR _ _ _
      (normalized_power_sum_le ha μ f hμ p (le_add_of_nonneg_right hδ.le))
      (normalized_power_sum_le hb μ g hμ q (le_add_of_nonneg_right hδ.le))
      (normalized_power_sum_le hc μ h hμ r (le_add_of_nonneg_right hδ.le))
    simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr p), abs_of_pos (inv_pos.mpr q), abs_of_pos (inv_pos.mpr r)] at H'
    field_simp [p,q,r] at H'
    linarith only [H']
  have ht : Filter.Tendsto (fun δ : ℝ => C*K*(A+δ)*(B+δ)*(D+δ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (C*K*A*B*D)) := by
    have ct : Continuous (fun δ : ℝ => C*K*(A+δ)*(B+δ)*(D+δ)) := by fun_prop
    simpa using (ct.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Filter.mem_of_superset self_mem_nhdsWithin bound)

end Real

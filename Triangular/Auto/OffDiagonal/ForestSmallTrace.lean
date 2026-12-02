module

public import Triangular.Auto.OffDiagonal.EndpointRowGap
public import Triangular.Auto.OffDiagonal.ForestLargeTrace
public import Triangular.Auto.OffDiagonal.BandSplit
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem rowGap_swap (d : ℕ) (J L : Matrix (SignedIndex d) (SignedIndex d) ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) : rowGap d L J f = rowGap d J L f := by
  have swap (A B : Matrix (SignedIndex d) (SignedIndex d) ℝ) :
      rowEnergy f (fromCols A B) = rowEnergy f (fromCols B A) := by
    rw [rowEnergy_fromCols _ _ _ hf,rowEnergy_fromCols _ _ _ hf,add_comm]
  have child a b : rowEnergy f (childRow d a b L J) =
      rowEnergy f (childRow d a (xor a b) J L) := by
    cases a <;> cases b <;> exact swap _ _
  simp only [rowGap,child,swap L J]
  simp [Bool.xor]
  ring

theorem forest_central_small_le (m : ℤ) (b N : ℕ) (roots : Finset Tile) (G H : Finset (ℕ × ℕ))
    {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (g h : ℕ × ℕ → ℝ)
    (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0) (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0) :
    let K := m+(b+N:ℕ)+1
    forestSum K roots N (centralRowGap m r v g h smallEnergy) ≤
      2*r^2*(squareArea m*G.card)+2*v^2*(squareArea m*H.card) := by
  intro K
  let J := fun q => gridEdge 1 b q r g
  let L := fun q => gridEdge 2 b q v h
  let T := descendants roots N
  have point q : centralEnergy m r v g h smallEnergy (m+b+1) q ≤
      2*((J q*(J q)ᵀ).trace+(L q*(L q)ᵀ).trace) := by
    rw [centralEnergy_at]; exact rowStar_small_terminal _ _
  rw [centralRowGap_sum _ _ _ _ _ _ _ _ _ smallEnergy_zero]
  apply (sub_le_self _ (mul_nonneg (by unfold squareArea; positivity)
    (sum_nonneg (fun _ _ => small_rowEnergy_nonneg _)))).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := T) fun q _ => point q)
    (show 0 ≤ squareArea (m+b+1) by unfold squareArea; positivity)).trans
  rw [← mul_sum,sum_add_distrib]
  have j := gridEdge_gram_mass_le m b 1 T G r hr g hg
  have l := gridEdge_gram_mass_le m b 2 T H v hv h hh
  dsimp only at j l
  dsimp only [J,L]
  linarith only [j,l]

theorem gridEdge_smul (d q v) (c r : ℝ) (g : ℕ × ℕ → ℝ) :
    c • gridEdge v d q r g = gridEdge v d q (c*r) g := by
  ext i j
  simp only [gridEdge,Matrix.smul_apply,smul_eq_mul]
  ring

def layerSmallTrace (m : ℤ) (E : Finset (ℕ × ℕ)) (D : Finset ℕ) (s t : ℝ)
    (f g h : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  let A := maskedGridEdge d (d+1) q E D s t (8*√(s*t))⁻¹ f
  let B := gridEdge 1 d q (√s) g
  let C := gridEdge 2 d q (√t) h
  |smallTrace (s*t) (signMatrix d) B C (signMatrix d*A*signMatrix d)|

theorem forest_smallTrace_le (m : ℤ) (b N : ℕ) (roots : Finset Tile) (E G H : Finset (ℕ × ℕ)) (D : Finset ℕ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (hG : s*G.card ≤ 2*E.card) (hH : t*H.card ≤ 2*E.card) (f g h : ℕ × ℕ → ℝ)
    (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0)
    (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0)
    (dg : ∀ p, g p ≠ 0 → fiberDensity E D p ≤ s)
    (dh : ∀ p, h p ≠ 0 → fiberDensity (E.image Prod.swap) D p ≤ t) :
    forestSum (m+(b+N:ℕ)+1) roots N (layerSmallTrace m E D s t f g h) ≤ 6500*(squareArea m*E.card) := by
  let K := m+(b+N:ℕ)+1
  let u := √(s*t)
  let a := (8*u)⁻¹
  let r := u⁻¹*√s
  let v := u⁻¹*√t
  let e := endpointRowGap m true E D s t a r f g
  let c := centralRowGap m r v g h smallEnergy
  let z := endpointRowGap m false E D s t a v f h
  let F := layerSmallTrace m E D s t f g h
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hs ht)
  have hu2 : u^2 = s*t := Real.sq_sqrt (mul_pos hs ht).le
  have sum : forestSum K roots N F ≤ 400*u^2*(forestSum K roots N e + forestSum K roots N c + forestSum K roots N z) := by
    let T := (range N).sigma (descendants roots)
    let k := fun x : Σ _ : ℕ, Tile => K-x.1
    let w := fun x => squareArea (k x)
    have point (x : Σ _ : ℕ, Tile) (hx : x ∈ T) : F (k x) x.2 ≤
        400*u^2*(e (k x) x.2+c (k x) x.2+z (k x) x.2) := by
      let d := (k x-m-1).toNat
      let A := maskedGridEdge d (d+1) x.2 E D s t a f
      let B := gridEdge 1 d x.2 (√s) g
      let C := gridEdge 2 d x.2 (√t) h
      have hi := mem_range.mp (mem_sigma.mp hx).1
      have hd : d+1 ∈ D := hD _ (by dsimp [d,k,K]; omega) (by dsimp [d,k,K]; omega)
      have loc := signedTriangle_small_le d A Bᵀ C hu ((maskedGridEdge_norm_le _ _ _ _ hs ht hd _ hf).trans (by norm_num))
      dsimp only at loc
      rw [hu2,transpose_transpose,← transpose_smul,transpose_transpose,
        rowGap_swap d (A) (u⁻¹ • C)ᵀ] at loc
      · simp only [B,C,gridEdge_smul] at loc
        simpa only [F,layerSmallTrace,e,c,z,endpointRowGap,centralRowGap,Bool.false_eq_true,↓reduceIte,hu2,A,d,r,v,a,u] using loc
      · exact smallEnergy_zero
    simp only [forestSum_eq_sum_sigma]
    change ∑ x ∈ T, w x * F (k x) x.2 ≤ _
    apply (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (point x hx)
      (show 0 ≤ w x by dsimp [w,squareArea]; positivity)).trans_eq
    simp only [mul_add,sum_add_distrib,mul_sum,T,w,k]
    apply congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_ <;>
      exact sum_congr rfl fun _ _ => by ring
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have he := forest_endpointRowGap_le m b N roots true E G D s t a r ha hr f g hf hg dg
  have hc := forest_central_small_le m b N roots G H hr hv g h hg hh
  have hz := forest_endpointRowGap_le m b N roots false E H D s t a v ha hv f h hf hh dh
  have bounds := mul_le_mul_of_nonneg_left (add_le_add (add_le_add he hc) hz) (show 0 ≤ 400*u^2 by positivity)
  have scale : u^2*a^2 = 1/64 := by dsimp [a]; field_simp; ring
  have rs : u^2*r^2 = s := by dsimp [r]; rw [mul_pow,inv_pow]; field_simp; exact Real.sq_sqrt hs.le
  have vs : u^2*v^2 = t := by dsimp [v]; rw [mul_pow,inv_pow]; field_simp; exact Real.sq_sqrt ht.le
  have Gcap := mul_le_mul_of_nonneg_left hG (show 0 ≤ squareArea m by unfold squareArea; positivity)
  have Hcap := mul_le_mul_of_nonneg_left hH (show 0 ≤ squareArea m by unfold squareArea; positivity)
  apply sum.trans (bounds.trans _)
  have pos : 0 ≤ squareArea m * E.card := by unfold squareArea; positivity
  linear_combination (norm := (ring_nf; linarith only [pos])) 3200*(squareArea m*E.card)*scale +
    1600*(squareArea m*G.card)*rs + 1600*(squareArea m*H.card)*vs + 1600*Gcap + 1600*Hcap

end TimeFrequency.DyadicTriangularHilbert

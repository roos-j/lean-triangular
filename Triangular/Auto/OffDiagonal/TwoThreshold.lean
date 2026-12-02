module

public import Triangular.Auto.OffDiagonal.ForestSmallTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The signed triangle on a square, with probability weights on each
of the three coordinate intervals. -/
def gridTriangle (d : ℕ) (q : Tile) (f g h : ℕ × ℕ → ℝ) :=
  (((2:ℝ)^(d+1))⁻¹)^3 * ∑ i : SignedIndex d, ∑ j : SignedIndex d, ∑ l : SignedIndex d,
    haarSign i.1 * haarSign j.1 * haarSign l.1 *
      f (projectedAtomPair 0 d q j l) * g (projectedAtomPair 1 d q i l) * h (projectedAtomPair 2 d q i j)

/-- On step inputs the normalized grid triangle times the tile area is the
original Haar integral, with the same sign on each of its eight octants. -/
theorem localForm_step_eq_gridTriangle (m : ℤ) (d : ℕ) (q : Tile) (S : Finset (ℕ × ℕ))
    (f g h : S → ℝ) :
    localForm (m+d+1) q (stepInput m S f) (stepInput m S g) (stepInput m S h) =
      squareArea (m+d+1) * gridTriangle d q (fun p => stepCoeff S p f)
        (fun p => stepCoeff S p g) (fun p => stepCoeff S p h) := by
  have hp : (2:ℝ)^(m+(d:ℤ)+1) = 2^m * 2^(d+1) := by
    rw [show m+(d:ℤ)+1 = m+((d+1:ℕ):ℤ) by omega, zpow_add₀ (by norm_num), zpow_natCast]
  have coeff : (2:ℝ)^(-(m+d+1)) * (2^m)^3 =
      squareArea (m+d+1) * (((2:ℝ)^(d+1))⁻¹)^3 := by
    rw [squareArea, two_mul, zpow_add₀ (by norm_num), _root_.zpow_neg, hp]
    field_simp
  rw [← stepLocalMap_apply, gridTriangle]
  simp only [stepLocalMap,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
    smul_eq_mul, coeff, ← mul_assoc]
  congr 1

/-- The support tests allow the normalized first edge to replace the
unmasked input in every summand of the original Haar trace. -/
theorem gridTriangle_scaled_trace (d : ℕ) (q : Tile) (E D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f g h : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (dg : ∀ p, g p ≠ 0 → fiberDensity E D p ≤ s)
    (dh : ∀ p, h p ≠ 0 → fiberDensity (E.image Prod.swap) D p ≤ t) :
    let A := maskedGridEdge d (d+1) q E D s t (8*√(s*t))⁻¹ f
    let B := gridEdge 1 d q (√s) g
    let C := gridEdge 2 d q (√t) h
    let Z := signMatrix d
    gridTriangle d q f g h = 8*(Z*C*Z*A*Z*Bᵀ).trace := by
  intro A B C Z
  let a := (8*√(s*t))⁻¹
  have scale : 8*a*√s*√t = 1 := by
    dsimp [a]; rw [Real.sqrt_mul hs.le]; field_simp
  dsimp only [Z,signMatrix]
  rw [trace_triangle,gridTriangle]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  let p := projectedAtomPair 0 d q j l
  let v := projectedAtomPair 1 d q i l
  let u := projectedAtomPair 2 d q i j
  let w := ((2:ℝ)^(d+1))⁻¹
  change w^3*(_*_*_*f p*g v*h u) = 8*(_*_*_*(w*a*(if p ∈ retainedSquares E D (d+1) s t then f p else 0))*
    (w*√s*g v)*(w*√t*h u))
  by_cases hg : g v = 0
  · simp [hg]
  by_cases hh : h u = 0
  · simp [hh]
  by_cases he : p ∈ E
  · have row := mem_retainedFibers_of_density_le _ _ _ q.first q.second i j (dh u hh)
    have col := mem_retainedFibers_of_density_le _ _ _ q.first q.third i l (dg v hg)
    rw [Tile.first_xor_third] at col
    have ok : p ∈ retainedSquares E D (d+1) s t :=
      (mem_retainedSquares_on E D d q.second q.third j l s t).mpr ⟨he,row,col⟩
    simp only [ite_true,ok]
    linear_combination -(w^3*haarSign i.1*haarSign j.1*haarSign l.1*f p*g v*h u)*scale
  · have hz := hf p
    simp [he] at hz
    simp [hz]

/-- Two fiber thresholds control the normalized absolute triangle sum by
the smallest support area times the square of a logarithm. -/
theorem forest_two_threshold (m : ℤ) (b N : ℕ) (roots : Finset Tile) (E G H : Finset (ℕ × ℕ))
    (D : Finset ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (hG : s*G.card ≤ 2*E.card) (hH : t*H.card ≤ 2*E.card)
    (f g h : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G then 1 else 0) (hh : ∀ p, |h p| ≤ if p ∈ H then 1 else 0)
    (dg : ∀ p, g p ≠ 0 → fiberDensity E D p ≤ s) (dh : ∀ p, h p ≠ 0 → fiberDensity (E.image Prod.swap) D p ≤ t) :
    let K := m+(b+N:ℕ)+1
    forestSum K roots N (fun k q => |gridTriangle (k-m-1).toNat q f g h|) ≤
      211000*(Real.log (2/(s*t)))^2*(squareArea m*E.card) := by
  intro K
  let L := Real.log (2/(s*t))
  let M := squareArea m*E.card
  let big := layerLargeTrace m E D s t f g h
  let small := layerSmallTrace m E D s t f g h
  have pt k q : |gridTriangle (k-m-1).toNat q f g h| ≤ 8*(big k q+small k q) := by
    let d := (k-m-1).toNat
    let A := maskedGridEdge d (d+1) q E D s t (8*√(s*t))⁻¹ f
    let B := gridEdge 1 d q (√s) g
    let C := gridEdge 2 d q (√t) h
    have eq := signedTriangle_trace_split d A Bᵀ C (s*t)
    rw [gridTriangle_scaled_trace d q E D hs ht f g h hf dg dh,abs_mul]
    change |(8:ℝ)| * |(signMatrix d*C*signMatrix d*A*signMatrix d*Bᵀ).trace| ≤ _
    rw [eq]; simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8), transpose_transpose]
    exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)
  have bound : forestSum K roots N (fun k q => |gridTriangle (k-m-1).toNat q f g h|) ≤
      8*(forestSum K roots N big+forestSum K roots N small) := by
    simp only [forestSum_eq_sum_sigma,mul_add,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have p := mul_le_mul_of_nonneg_left (pt (K-x.1) x.2) (show 0 ≤ squareArea (K-x.1) by unfold squareArea; positivity)
    linarith only [p]
  have hi := forest_largeTrace_le m b N roots E G H D hs ht hs' ht' hD hG hH f g h hf hg hh
  have lo := forest_smallTrace_le m b N roots E G H D hs ht hD hG hH f g h hf hg hh dg dh
  have l : 1/2 ≤ L := by
    have cap : s*t ≤ 1 := (mul_le_mul hs' ht' ht.le zero_le_one).trans_eq (one_mul _)
    have := Real.log_le_log (by norm_num : (0:ℝ)<2)
      ((le_div_iff₀ (mul_pos hs ht)).mpr (by linarith : 2*(s*t) ≤ 2))
    dsimp [L]; linarith [Real.log_two_gt_d9]
  have l2 : (1/4:ℝ) ≤ L^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) l]
  apply bound.trans
  change forestSum K roots N big ≤ 256*L^2*M at hi
  change forestSum K roots N small ≤ 6500*M at lo
  change _ ≤ 211000*L^2*M
  have hM : 0 ≤ M := by dsimp [M,squareArea]; positivity
  nlinarith only [hi,lo,hM,mul_le_mul_of_nonneg_right l2 hM]

end TimeFrequency.DyadicTriangularHilbert

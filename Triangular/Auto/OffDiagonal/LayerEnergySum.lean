module

public import Triangular.Auto.OffDiagonal.LayerMixedEnergy
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

theorem gridEdge_norm_le (v d q) {a : ℝ} (ha : 0 ≤ a) (g : ℕ × ℕ → ℝ)
    (hg : ∀ p, |g p| ≤ 1) : ‖gridEdge v d q a g‖ ≤ a := by
  let w := ((2:ℝ)^(d+1))⁻¹
  have hw : 0 ≤ w*a := by dsimp [w]; positivity
  have entry i j : ‖gridEdge v d q a g i j‖ ≤ w*a := by
    change |(w*a)*g _| ≤ w*a
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hg _)
  have tot : ∑ _ : SignedIndex d, w*a = a := by
    have card : Fintype.card (SignedIndex d) = 2^(d+1) := by simp [SignedIndex,pow_succ,Nat.mul_comm]
    simp only [w,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have row i := (sum_le_sum fun j _ => entry i j).trans_eq tot
  have col j := (sum_le_sum fun i _ => entry i j).trans_eq tot
  simpa only [Real.sqrt_mul_self ha] using (gridEdge v d q a g).l2_opNorm_le_sqrt_row_mul_col ha ha row col

theorem endpoint_gram_cap {ι : Type*} [Fintype ι] [DecidableEq ι] (column : Bool)
    (J : Matrix ι ι ℝ) (h : ‖J‖ ≤ 1/4) :
    let X := if column then Jᵀ*J else J*Jᵀ
    X.PosSemidef ∧ X ≤ (1/16 : ℝ) • 1 ∧ (1-X).PosDef := by
  intro X
  have ps : X.PosSemidef := by
    cases column
    · simpa [X] using posSemidef_self_mul_conjTranspose J
    · simpa [X] using posSemidef_conjTranspose_mul_self J
  have cap : X ≤ (1/16 : ℝ) • 1 := by
    have hsq : ‖J‖^2 ≤ 1/16 := by nlinarith [mul_self_le_mul_self (norm_nonneg _) h]
    have op : X ≤ ‖J‖^2 • 1 := by
      cases column
      · exact J.mul_transpose_le_opNorm_sq
      · exact J.transpose_mul_le_opNorm_sq
    exact op.trans (smul_le_smul_of_nonneg_right hsq zero_le_one)
  have pos := (PosDef.one (n := ι) (R := ℝ)).smul (by norm_num : (0:ℝ)<15/16)
  have rem := nonneg_iff_posSemidef.mp (sub_nonneg.mpr cap)
  refine ⟨ps,cap,?_⟩
  convert! pos.add_posSemidef rem using 1
  module

/-- The energy field on all levels referred to the common fine-grid level m.
The offset is one for the parent mask and zero for the current mask. -/
def layerMixedEnergy (m : ℤ) (column : Bool) (offset : ℕ) (E : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (s t : ℝ) (f g : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  let J := maskedGridEdge d (d+1+offset) q E D s t (8*√(s*t))⁻¹ f
  let G := gridEdge (if column then 1 else 2) d q (√(if column then s else t)) g
  vertexMixedEnergy column (s*t) J G

theorem layerMixedEnergy_at (m : ℤ) (d : ℕ) (column : Bool) (offset : ℕ) (q : Tile)
    (E D) (s t : ℝ) (f g : ℕ × ℕ → ℝ) :
    layerMixedEnergy m column offset E D s t f g (m + d + 1) q =
      vertexMixedEnergy column (s*t) (maskedGridEdge d (d+1+offset) q E D s t (8*√(s*t))⁻¹ f)
        (gridEdge (if column then 1 else 2) d q (√(if column then s else t)) g) := by
  let F := fun n : ℕ => vertexMixedEnergy column (s*t)
    (maskedGridEdge n (n+1+offset) q E D s t (8*√(s*t))⁻¹ f)
    (gridEdge (if column then 1 else 2) n q (√(if column then s else t)) g)
  exact congrArg F (show (m+(d:ℤ)+1-m-1).toNat = d by omega)

/-- Total mixed energy on the terminal squares, with their actual masked
and ancillary edge matrices and the respective support-area bounds. -/
theorem terminal_mixed_mass_le (m : ℤ) (d : ℕ) (column : Bool) (T : Finset Tile)
    (E G₀ : Finset (ℕ × ℕ)) (D : Finset ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1) (hd : d+1 ∈ D)
    (hG : (if column then s else t)*G₀.card ≤ 2*E.card)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G₀ then 1 else 0) :
    squareArea (m+d+1) * ∑ q ∈ T, layerMixedEnergy m column 0 E D s t f g (m+d+1) q ≤
      (2*Real.log (1+1/(s*t))+9/32)*(squareArea m*E.card) := by
  let δ := s*t
  let gain := (8*√δ)⁻¹
  let u := if column then s else t
  let v : Fin 3 := if column then 1 else 2
  let M := squareArea m*E.card
  let A := squareArea (m+d+1)
  let J := fun q => maskedGridEdge d (d+1) q E D s t gain f
  let G := fun q => gridEdge v d q (√u) g
  let X := fun q => if column then (J q)ᵀ*J q else J q*(J q)ᵀ
  let Y := fun q => (G q)ᵀ*G q
  let c := Real.log (1+1/δ)+1/8
  have hδ : 0 < δ := mul_pos hs ht
  have hu : 0 ≤ u := by cases column <;> first | exact hs.le | exact ht.le
  have hu' : u ≤ 1 := by cases column <;> first | exact hs' | exact ht'
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
  have hA : 0 ≤ A := by dsimp [A,squareArea]; positivity
  have trX q : (X q).trace = (J q*(J q)ᵀ).trace := by cases column <;> simp [X, trace_mul_comm (J q)ᵀ]
  have trY q : (Y q).trace = (G q*(G q)ᵀ).trace := trace_mul_comm _ _
  have massX : A * ∑ q ∈ T, (X q).trace ≤ gain^2*M := by
    simp only [trX]
    exact maskedGridEdge_gram_mass_le m d (d+1) T E D s t gain (by dsimp [gain]; positivity) f hf
  have massY : A * ∑ q ∈ T, (Y q).trace ≤ 2*M := by
    simp only [trY]
    exact layerEdge_gram_mass_le m d v T E G₀ hu hG g hg
  have point q : mixedEnergy δ (X q) (Y q) ≤ c*(Y q).trace + 2*δ*(X q).trace := by
    obtain ⟨ps,cap,_⟩ := endpoint_gram_cap column (J q) ((maskedGridEdge_norm_le d q E D hs ht hd f hf).trans (by norm_num))
    have gn := gridEdge_norm_le v d q (Real.sqrt_nonneg u) g (fun p => (hg p).trans (by split <;> norm_num))
    have g1 : ‖G q‖ ≤ 1 := gn.trans ((Real.sqrt_le_iff).mpr ⟨zero_le_one,by simpa using hu'⟩)
    have hsq : ‖G q‖^2 ≤ 1 := by nlinarith [mul_self_le_mul_self (norm_nonneg _) g1]
    have capY := ((G q).transpose_mul_le_opNorm_sq).trans
      (smul_le_smul_of_nonneg_right hsq (zero_le_one : (0:Matrix (SignedIndex d) _ ℝ) ≤ 1))
    exact mixedEnergy_terminal_bound hδ ps (by simpa [Y] using posSemidef_conjTranspose_mul_self (G q))
      cap (by simpa [Y] using capY)
  have scale : 64*gain^2*δ = 1 := by
    dsimp [gain]
    rw [_root_.mul_inv_rev,mul_pow,inv_pow,Real.sq_sqrt hδ.le]
    field_simp
    ring
  simp only [layerMixedEnergy_at,Nat.add_zero]
  change A * ∑ q ∈ T, mixedEnergy δ (X q) (Y q) ≤ (2*Real.log (1+1/δ)+9/32)*M
  calc
    _ ≤ A * ∑ q ∈ T, (c*(Y q).trace + 2*δ*(X q).trace) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => point q) hA
    _ = c*(A*∑ q ∈ T, (Y q).trace) + (2*δ)*(A*∑ q ∈ T, (X q).trace) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]; ring
    _ ≤ c*(2*M) + (2*δ)*(gain^2*M) := add_le_add (mul_le_mul_of_nonneg_left massY hc)
      (mul_le_mul_of_nonneg_left massX (by positivity))
    _ = _ := by dsimp only [c]; linear_combination M/32*scale

/-- The total mixed-energy increment on actual dyadic squares. It is uniform
in the forest depth, the fine-grid level and the number of roots. -/
theorem forest_mixed_energy_le (m : ℤ) (b N : ℕ) (roots : Finset Tile) (column : Bool)
    (E G₀ : Finset (ℕ × ℕ)) (D : Finset ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (hG : (if column then s else t)*G₀.card ≤ 2*E.card)
    (f g : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0)
    (hg : ∀ p, |g p| ≤ if p ∈ G₀ then 1 else 0) :
    let K := m + (b+N:ℕ) + 1
    let energy := fun offset => layerMixedEnergy m column offset E D s t f g
    forestGap K roots N (energy 0) (energy 1) ≤
      (2*Real.log (1+1/(s*t))+41/32)*(squareArea m*E.card) := by
  intro K energy
  let R := fun d => retainedSquares E D (d+1) s t
  let d := fun n => b+(N-n)
  let M := squareArea m*E.card
  have k_eq n (hn : n ≤ N) : K-(n:ℤ) = m + d n + 1 := by dsimp [K,d]; omega
  have root q (_ : q ∈ roots) : 0 ≤ energy 0 K q := by
    dsimp only [energy,K]
    rw [layerMixedEnergy_at]
    have h := maskedGridEdge_norm_le (b+N) q E D hs ht (hD _ (by omega) le_rfl) f hf
    obtain ⟨ps,_,hp⟩ := endpoint_gram_cap column _ (h.trans (by norm_num))
    apply mixedEnergy_nonneg (mul_pos hs ht) ps hp
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self
      (gridEdge (if column then 1 else 2) (b+N) q (√(if column then s else t)) g)
  have loss n (hn : n < N) (q : Tile) (_ : q ∈ descendants roots (n+1)) :
      energy 1 (K-(n+1:ℕ)) q - energy 0 (K-(n+1:ℕ)) q ≤
        1*((localSupportAtoms 0 (d (n+1)) q (R (d n) \ R (d (n+1)))).card *
          (((2:ℝ)^(d (n+1)+1))⁻¹)^2) := by
    let z := Tile.parentBitsEquiv q
    have child : z.1.child z.2.1 z.2.2 = q := Tile.parentBitsEquiv.symm_apply_apply q
    have dt : d n + 1 = d (n+1)+2 := by dsimp [d]; omega
    have h := native_child_mixed_loss column (d (n+1)) z.1 z.2.1 z.2.2 E D hs ht
      (hD _ (by dsimp [d]; omega) (by dsimp [d]; omega)) f hf g
      (fun p => (hg p).trans (by split <;> norm_num))
    dsimp only [energy]
    rw [k_eq (n+1) hn,layerMixedEnergy_at,layerMixedEnergy_at]
    simpa only [R,dt,child,one_mul,Nat.add_zero] using h
  have bound := forestGap_le_terminal_add_support m b N roots E R
    (fun i j h => retainedSquares_mono E D s t (Nat.add_le_add_right h 1))
    (filter_subset ..) (show (0:ℝ) ≤ 1 by norm_num) (energy 0) (energy 1)
  simp only [Nat.sub_zero] at bound
  specialize bound root loss
  have terminal := terminal_mixed_mass_le m b column (descendants roots N) E G₀ D
    hs ht hs' ht' (hD _ le_rfl (by omega)) hG f g hf hg
  have hk : K-(N:ℤ) = m+b+1 := by dsimp [K]; omega
  change forestGap K roots N (energy 0) (energy 1) ≤
    squareArea (K-N)*(∑ q ∈ descendants roots N, energy 0 (K-N) q) + 1*M at bound
  rw [hk,one_mul] at bound
  change squareArea (m+b+1)*(∑ q ∈ descendants roots N, energy 0 (m+b+1) q) ≤ _ at terminal
  apply bound.trans
  calc
    _ ≤ (2*Real.log (1+1/(s*t))+9/32)*M+M := add_le_add_left terminal M
    _ = _ := by dsimp [M]; ring

end TimeFrequency.DyadicTriangularHilbert

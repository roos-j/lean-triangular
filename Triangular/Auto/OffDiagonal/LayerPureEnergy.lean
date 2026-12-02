module

public import Triangular.Auto.OffDiagonal.LayerEnergySum
public import Triangular.Auto.OffDiagonal.PureEnergy
import Mathlib.Tactic

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

def quarticEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) := ((Jᵀ*J)^2).trace

theorem quarticEnergy_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) :
    quarticEnergy Jᵀ = quarticEnergy J := by
  simp only [quarticEnergy,transpose_transpose,sq]
  rw [Matrix.mul_assoc J Jᵀ (J*Jᵀ),trace_mul_comm J]
  simp only [Matrix.mul_assoc]

private theorem quarticEnergy_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ)
    (h : ‖J‖ ≤ 1) : 0 ≤ quarticEnergy J ∧ quarticEnergy J ≤ (J*Jᵀ).trace := by
  have ps : (Jᵀ*J).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self J
  have cap := J.transpose_mul_le_opNorm_sq.trans (smul_le_smul_of_nonneg_right
    (show ‖J‖^2 ≤ 1 by nlinarith [mul_self_le_mul_self (norm_nonneg _) h]) zero_le_one)
  have ev := ps.eigenvalues_le_of_le_smul_one cap
  rw [quarticEnergy,← cfc_pow_id (R := ℝ) (Jᵀ*J) 2 ps.1.isSelfAdjoint,ps.1.trace_cfc,
    trace_mul_comm J,ps.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  exact ⟨sum_nonneg fun i _ => sq_nonneg _,sum_le_sum fun i _ => by
    simpa only [sq] using mul_le_of_le_one_right (ps.eigenvalues_nonneg i) (ev i)⟩

theorem native_child_quartic_loss (d : ℕ) (q : Tile) (a b : Bool) (E D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : d+2 ∈ D)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    let c := q.child a b
    let gain := (8*√(s*t))⁻¹
    let R := fun e => retainedSquares E D e s t
    let J := maskedGridEdge d (d+2) c E D s t gain f
    let K := maskedGridEdge d (d+1) c E D s t gain f
    quarticEnergy J - quarticEnergy K ≤ (2*gain^2)*
      ((localSupportAtoms 0 d c (R (d+2) \ R (d+1))).card * (((2:ℝ)^(d+1))⁻¹)^2) := by
  intro c gain R J K
  let rows := retainedFibers (E.image Prod.swap) D d c.second c.third t
  let cols := retainedFibers E D d c.third c.second s
  have proj : K = maskProjection rows * J * maskProjection cols := maskedGridEdge_tighten ..
  have hg : 0 ≤ gain := by dsimp [gain]; positivity
  have rc := native_child_masked_sums d q a b E D hs ht hd f hf
  have op := J.l2_opNorm_le_sqrt_row_mul_col (mul_nonneg (mul_nonneg (by norm_num) hg) ht.le)
    (mul_nonneg (mul_nonneg (by norm_num) hg) hs.le) rc.1 rc.2
  have small : (2*gain*t)*(2*gain*s) = 1/16 := by
    dsimp [gain]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hs ht)).ne']
    nlinarith [Real.sq_sqrt (mul_pos hs ht).le]
  rw [small] at op
  have one : ‖J‖ ≤ 1 := op.trans ((Real.sqrt_le_iff).mpr ⟨zero_le_one,by norm_num⟩)
  have gs := smul_le_smul_of_nonneg_right (show ‖J‖^2 ≤ 1 by
    nlinarith [mul_self_le_mul_self (norm_nonneg _) one])
    (zero_le_one : (0 : Matrix (SignedIndex d) (SignedIndex d) ℝ) ≤ 1)
  have loss := (trace_cfc_gram_compression J _ _ (maskProjection_hermitian rows) (maskProjection_sq rows)
    (maskProjection_hermitian cols) (maskProjection_sq cols) zero_le_one (J.transpose_mul_le_opNorm_sq.trans gs)
    (J.mul_transpose_le_opNorm_sq.trans gs) (fun x : ℝ => x^2) (by norm_num) (L := 2)
    (fun x y hx hxy hy => ⟨sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2),by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-(y+x) by linarith)]⟩)).2
  have herm (A : Matrix (SignedIndex d) (SignedIndex d) ℝ) : (Aᵀ*A).IsHermitian := by
    simpa using isHermitian_conjTranspose_mul_self A
  rw [← proj,cfc_pow_id _ _ (herm J).isSelfAdjoint,cfc_pow_id _ _ (herm K).isSelfAdjoint] at loss
  have diff := maskedGridEdge_change d c E D s t gain hg f (fun p => (hf p).trans (by split <;> norm_num))
  have h := (discarded_entry_sums (J-K) _ (by positivity : 0 ≤ ((2:ℝ)^(d+1))⁻¹) diff).2
  exact loss.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))

def layerQuarticEnergy (m : ℤ) (offset : ℕ) (E : Finset (ℕ × ℕ)) (D : Finset ℕ)
    (s t : ℝ) (f : ℕ × ℕ → ℝ) (k : ℤ) (q : Tile) :=
  let d := (k-m-1).toNat
  quarticEnergy (maskedGridEdge d (d+1+offset) q E D s t (8*√(s*t))⁻¹ f)

theorem layerQuarticEnergy_at (m : ℤ) (d offset : ℕ) (q : Tile) (E D) (s t : ℝ) (f : ℕ × ℕ → ℝ) :
    layerQuarticEnergy m offset E D s t f (m+d+1) q =
      quarticEnergy (maskedGridEdge d (d+1+offset) q E D s t (8*√(s*t))⁻¹ f) := by
  exact congrArg (fun n : ℕ => quarticEnergy (maskedGridEdge n (n+1+offset) q E D s t (8*√(s*t))⁻¹ f))
    (show (m+(d:ℤ)+1-m-1).toNat = d by omega)

/-- Total fourth-power Gram increment in a finite forest. -/
theorem forest_quartic_energy_le (m : ℤ) (b N : ℕ) (roots : Finset Tile) (E D) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hD : ∀ j, b+1 ≤ j → j ≤ b+N+1 → j ∈ D)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p, |f p| ≤ if p ∈ E then 1 else 0) :
    let gain := (8*√(s*t))⁻¹
    let K := m + (b+N:ℕ) + 1
    let energy := fun offset => layerQuarticEnergy m offset E D s t f
    forestGap K roots N (energy 0) (energy 1) ≤ 3*gain^2*(squareArea m*E.card) := by
  intro gain K energy
  let d := fun n => b+(N-n)
  let R := fun j => retainedSquares E D (j+1) s t
  let M := squareArea m*E.card
  have root q (_ : q ∈ roots) : 0 ≤ energy 0 K q := by
    dsimp only [energy,K]
    rw [layerQuarticEnergy_at]
    exact (quarticEnergy_bounds _ ((maskedGridEdge_norm_le (b+N) q E D hs ht (hD _ (by omega) le_rfl) f hf).trans
      (by norm_num))).1
  have loss n (hn : n < N) (q : Tile) (_ : q ∈ descendants roots (n+1)) :
      energy 1 (K-(n+1:ℕ)) q - energy 0 (K-(n+1:ℕ)) q ≤
        (2*gain^2)*((localSupportAtoms 0 (d (n+1)) q (R (d n) \ R (d (n+1)))).card *
          (((2:ℝ)^(d (n+1)+1))⁻¹)^2) := by
    let z := Tile.parentBitsEquiv q
    have child : z.1.child z.2.1 z.2.2 = q := Tile.parentBitsEquiv.symm_apply_apply q
    have dt : d n + 1 = d (n+1)+2 := by dsimp [d]; omega
    have hk : K-(n+1:ℕ) = m + d (n+1) + 1 := by dsimp [K,d]; omega
    have h := native_child_quartic_loss (d (n+1)) z.1 z.2.1 z.2.2 E D hs ht
      (hD _ (by dsimp [d]; omega) (by dsimp [d]; omega)) f hf
    dsimp only [energy]
    rw [hk,layerQuarticEnergy_at,layerQuarticEnergy_at]
    simpa only [R,dt,child,Nat.add_zero] using h
  have H := forestGap_le_terminal_add_support m b N roots E R
    (fun i j h => retainedSquares_mono E D s t (Nat.add_le_add_right h 1))
    (filter_subset ..) (show (0:ℝ) ≤ 2*gain^2 by positivity) (energy 0) (energy 1)
  simp only [Nat.sub_zero] at H
  specialize H root loss
  let A := fun q => maskedGridEdge b (b+1) q E D s t gain f
  have terminal := maskedGridEdge_gram_mass_le m b (b+1) (descendants roots N) E D s t gain
    (by dsimp [gain]; positivity) f hf
  have point q : energy 0 (m+b+1) q ≤ (A q*(A q)ᵀ).trace := by
    dsimp only [energy]
    rw [layerQuarticEnergy_at]
    exact (quarticEnergy_bounds (A q) ((maskedGridEdge_norm_le b q E D hs ht (hD _ le_rfl (by omega)) f hf).trans
      (by norm_num))).2
  have bound : squareArea (m+b+1)*(∑ q ∈ descendants roots N, energy 0 (m+b+1) q) ≤ gain^2*M :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => point q) (by unfold squareArea; positivity)).trans terminal
  change forestGap K roots N (energy 0) (energy 1) ≤ squareArea (K-N)*
    (∑ q ∈ descendants roots N, energy 0 (K-N) q) + (2*gain^2)*M at H
  rw [show K-(N:ℤ) = m+b+1 by dsimp [K]; omega] at H
  apply H.trans
  calc
    _ ≤ gain^2*M + (2*gain^2)*M := add_le_add_left bound _
    _ = _ := by dsimp [M]; ring

end TimeFrequency.DyadicTriangularHilbert

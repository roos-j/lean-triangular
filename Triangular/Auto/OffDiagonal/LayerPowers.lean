module

public import Triangular.Auto.OffDiagonal.DensityLayers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

/-- The fourth power of the layer count is absorbed by arbitrary positive
powers of the two area ratios, with a constant independent of those ratios. -/
theorem layer_count_power {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R S : ℝ} (_ : 1 ≤ R) (_ : 1 ≤ S) (n l : ℕ),
      (n:ℝ) ≤ 2*Real.log R+1 → (l:ℝ) ≤ 2*Real.log S+1 →
      ((n:ℝ)+l+2)^4 ≤ C*R^b*S^c := by
  let δ := min b c
  have hd : 0 < δ := lt_min hb hc
  let c₀ := 16/δ^4
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  refine ⟨c₀*24*Real.exp (2*δ), by positivity, ?_⟩
  intro R S hR hS n l hn hl
  let x := Real.log R
  let y := Real.log S
  let t := δ*(x+y+2)
  have hx : 0 ≤ x := Real.log_nonneg hR
  have hy : 0 ≤ y := Real.log_nonneg hS
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have tay := Real.pow_div_factorial_le_exp t ht 4
  have coef : t^4 ≤ 24*Real.exp t := by norm_num [Nat.factorial] at tay; linarith
  have ht' : t ≤ 2*δ+x*b+y*c := by
    dsimp [t]
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left b c) hx,
      mul_le_mul_of_nonneg_left (min_le_right b c) hy]
  calc
    _ ≤ (2*(x+y+2))^4 := pow_le_pow_left₀ (by positivity) (by dsimp [x,y]; linarith) 4
    _ = c₀*t^4 := by dsimp [c₀,t]; field_simp; ring
    _ ≤ c₀*(24*Real.exp (2*δ+x*b+y*c)) :=
      mul_le_mul_of_nonneg_left (coef.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht') (by norm_num))) hc₀
    _ = _ := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hR),Real.rpow_def_of_pos (zero_lt_one.trans_le hS),
        Real.exp_add,Real.exp_add]; dsimp [x,y]; ring

theorem area_ratio_powers {a b c M G H : ℝ} (hM : 0 < M) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (abc : a+b+c=1) : M*(G/M)^b*(H/M)^c = M^a*G^b*H^c := by
  rw [Real.div_rpow hG hM.le,Real.div_rpow hH hM.le]
  have eq : M^a*M^b*M^c=M := by rw [← Real.rpow_add hM,← Real.rpow_add hM,abc,Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hM b),ne_of_gt (Real.rpow_pos_of_pos hM c)]
  linear_combination -(G^b*H^c)*eq

end TimeFrequency.DyadicTriangularHilbert

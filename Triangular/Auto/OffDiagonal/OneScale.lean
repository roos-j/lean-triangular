module

public import Triangular.Auto.OffDiagonal.StepInput
public import Triangular.Auto.OffDiagonal.HolderMarginals
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

instance : SFinite μ1 := by unfold μ1; infer_instance

def intervalVolume (k : ℤ) (n : ℕ) := μ1.restrict (interval k n)

instance (k : ℤ) (n : ℕ) : IsFiniteMeasure (intervalVolume k n) :=
  ⟨by simp [intervalVolume,halfLine_interval]⟩

/-- The factor from the definition of the local form is incorporated into the
box measure, giving each pair projection exactly its ordinary area measure. -/
def tileVolume (k : ℤ) (q : Tile) : Measure (ℝ × ℝ × ℝ) :=
  ENNReal.ofReal ((2:ℝ)^(-k)) • (intervalVolume k q.first).prod
    ((intervalVolume k q.second).prod (intervalVolume k q.third))

def edgePoint : Fin 3 → (ℝ × ℝ × ℝ) → (ℝ × ℝ)
  | 0 => Prod.snd
  | 1 => Prod.map id Prod.snd
  | 2 => Prod.map id Prod.fst

theorem measurable_edgePoint (v : Fin 3) : Measurable (edgePoint v) := by
  fin_cases v <;> dsimp [edgePoint] <;> fun_prop

theorem tileVolume_marginal (k : ℤ) (q : Tile) (v : Fin 3) :
    (tileVolume k q).map (edgePoint v) = μ2.restrict (gridSquare k (Tile.projection v q)) := by
  have mass (n : ℕ) : intervalVolume k n univ = ENNReal.ofReal ((2:ℝ)^k) := by
    simp [intervalVolume,halfLine_interval]
  have cancel : ENNReal.ofReal ((2:ℝ)^(-k)) * ENNReal.ofReal ((2:ℝ)^k) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),zpow_neg,inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]
  have h (i j : ℕ) : (intervalVolume k i).prod (intervalVolume k j) = μ2.restrict (gridSquare k (i,j)) :=
    Measure.prod_restrict ..
  unfold tileVolume
  rw [Measure.map_smul _ (measurable_edgePoint v).aemeasurable]
  match v with
  | 0 =>
    rw [show edgePoint 0 = Prod.snd from rfl,Measure.map_snd_prod,mass,smul_smul,cancel,one_smul,h]
    rfl
  | 1 =>
    rw [show edgePoint 1 = Prod.map id Prod.snd from rfl,← Measure.map_prod_map _ _ measurable_id measurable_snd,
      Measure.map_id,Measure.map_snd_prod,Measure.prod_smul_right,mass,smul_smul,cancel,one_smul,h]
    rfl
  | 2 =>
    rw [show edgePoint 2 = Prod.map id Prod.fst from rfl,← Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_id,Measure.map_fst_prod,Measure.prod_smul_right,mass,smul_smul,cancel,one_smul,h]
    rfl

theorem tileSum_marginal_le (k : ℤ) (u : Finset Tile) (v : Fin 3) :
    (Measure.sum (fun q : u => tileVolume k q)).map (edgePoint v) ≤ μ2 := by
  rw [Measure.map_sum (measurable_edgePoint v).aemeasurable]
  simp_rw [tileVolume_marginal]
  rw [← Measure.restrict_iUnion (s := fun i : u => gridSquare k (Tile.projection v i.val))]
  · exact Measure.restrict_le_self
  · exact fun i j hij => gridSquare_disjoint k ((Tile.projection v).injective.ne (Subtype.coe_ne_coe.mpr hij))
  · exact fun i => gridSquare_measurable ..


def haarProduct (k : ℤ) (q : Tile) (x : ℝ × ℝ × ℝ) :=
  haar k q.first x.1 * haar k q.second x.2.1 * haar k q.third x.2.2

theorem abs_haarProduct (k : ℤ) (q : Tile) (x : ℝ × ℝ × ℝ) :
    |haarProduct k q x| =
      (interval k q.first ×ˢ (interval k q.second ×ˢ interval k q.third)).indicator 1 x := by
  simp only [haarProduct,abs_mul,abs_haar,Set.indicator,Set.mem_prod]
  split_ifs <;> simp_all

theorem localForm_eq_tileIntegral {𝕂 : Type*} [RCLike 𝕂] (k : ℤ) (q : Tile) (F G H : ℝ × ℝ → 𝕂) :
    localForm k q F G H = ∫ x, haarProduct k q x •
      (F (edgePoint 0 x) * G (edgePoint 1 x) * H (edgePoint 2 x)) ∂tileVolume k q := by
  rw [tileVolume,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),intervalVolume,intervalVolume,
    intervalVolume,Measure.prod_restrict,Measure.prod_restrict, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro x hx
    have h := abs_haarProduct k q x
    rw [indicator_of_notMem hx, abs_eq_zero] at h
    simp [h]

theorem localForm_le_tileIntegral {𝕂 : Type*} [RCLike 𝕂] (k : ℤ) (q : Tile) (F G H : ℝ × ℝ → 𝕂) :
    ‖localForm k q F G H‖ₑ ≤ ∫⁻ x, ‖F (edgePoint 0 x) * G (edgePoint 1 x) * H (edgePoint 2 x)‖ₑ
      ∂tileVolume k q := by
  rw [localForm_eq_tileIntegral]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro x
  dsimp only
  rw [eNorm_smul,Real.eNorm_eq_ofReal_abs,abs_haarProduct]
  simp only [indicator]
  split <;> simp

/-- The sharp trilinear estimate at one fixed scale, for real or complex inputs. -/
theorem oneScale_holder {𝕂 : Type*} [RCLike 𝕂] {p q r : ℝ≥0∞} (hs : p⁻¹+q⁻¹+r⁻¹=1)
    {F G H : ℝ × ℝ → 𝕂} (hf : MemLp F p μ2) (hg : MemLp G q μ2) (hh : MemLp H r μ2) (k : ℤ) :
    ∑' t, ‖localForm k t F G H‖ₑ ≤ eLpNorm F p μ2 * eLpNorm G q μ2 * eLpNorm H r μ2 := by
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have h := lintegral_triple_le_of_marginals (measurable_edgePoint 0) (measurable_edgePoint 1)
    (measurable_edgePoint 2) (tileSum_marginal_le k s 0) (tileSum_marginal_le k s 1) (tileSum_marginal_le k s 2)
    hs hf hg hh
  rw [Measure.sum_fintype,lintegral_finsetSum_measure] at h
  rw [← s.sum_attach,attach_eq_univ]
  exact (sum_le_sum fun (t : s) _ => localForm_le_tileIntegral k t.val F G H).trans h

end TimeFrequency.DyadicTriangularHilbert

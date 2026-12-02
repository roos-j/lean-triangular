module

public import Triangular.Auto.OffDiagonal.StepInput
import Mathlib.Tactic

@[expose] public section

open Set Finset
noncomputable section

namespace TimeFrequency.DyadicTriangularHilbert

open Triangular

/-- The index of the half-open interval containing a point of the half-line. -/
def intervalIndex (m : ℤ) (x : ℝ) : ℕ := ⌊x / (2:ℝ)^m⌋₊

theorem mem_interval_index (m : ℤ) {x : ℝ} (hx : 0 ≤ x) : x ∈ interval m (intervalIndex m x) := by
  have hp : 0 < (2:ℝ)^m := by positivity
  constructor
  · exact (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le)))
  · exact ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x / (2:ℝ)^m))).trans_eq (mul_comm _ _)

theorem stepInput_off_quadrant (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) {x : ℝ × ℝ}
    (hx : ¬ (0 ≤ x.1 ∧ 0 ≤ x.2)) : stepInput m s v x = 0 := by
  apply sum_eq_zero
  intro i _
  apply indicator_of_notMem
  intro h
  exact hx ⟨le_trans (by positivity) h.1.1,le_trans (by positivity) h.2.1⟩

/-- A finite support at a coarse level becomes the union of all its fine atoms. -/
def refineSupport (d : ℕ) (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  s.biUnion fun q => (univ : Finset (Fin (2^d) × Fin (2^d))).image fun ij =>
    (q.1*2^d+ij.1.val,q.2*2^d+ij.2.val)

theorem interval_subset_parent (m : ℤ) (d n : ℕ) :
    interval m n ⊆ interval (m+d) (n/2^d) := by
  let i : Fin (2^d) := ⟨n%2^d, Nat.mod_lt _ (by positivity)⟩
  have he : n = (n / 2^d)*2^d+i.val := by
    simpa [i,Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div n (2^d)).symm
  rw [← atom_partition m d (n/2^d)]
  exact (show interval m n = atom m d (n/2^d) i from congrArg (interval m) he).subset.trans
    (subset_iUnion _ i)

/-- Every fine square belongs to the coarse square obtained by integer division. -/
theorem gridSquare_subset_parent (m : ℤ) (d : ℕ) (q : ℕ × ℕ) :
    gridSquare m q ⊆ gridSquare (m+d) (q.1/2^d,q.2/2^d) :=
  Set.prod_mono (interval_subset_parent ..) (interval_subset_parent ..)

theorem mem_refineSupport_iff (d : ℕ) (s : Finset (ℕ × ℕ)) (q : ℕ × ℕ) :
    q ∈ refineSupport d s ↔ (q.1/2^d,q.2/2^d) ∈ s := by
  have hp : 0 < 2^d := by positivity
  simp only [refineSupport,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,ij,rfl⟩
    simpa [Nat.mul_comm _ (2^d),Nat.mul_add_div hp, Nat.div_eq_of_lt ij.1.isLt, Nat.div_eq_of_lt ij.2.isLt] using ha
  · intro h
    refine ⟨_,h,(⟨q.1%2^d,Nat.mod_lt _ hp⟩,⟨q.2%2^d,Nat.mod_lt _ hp⟩),?_⟩
    apply Prod.ext <;> dsimp <;> rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

/-- All values on a parent square are retained when the common atom grid is refined. -/
theorem stepInput_refine (m : ℤ) (d : ℕ) (s : Finset (ℕ × ℕ)) (v : s → ℝ) :
    stepInput m (refineSupport d s) (fun i =>
      v ⟨(i.val.1/2^d,i.val.2/2^d),(mem_refineSupport_iff ..).mp i.property⟩) = stepInput (m+d) s v := by
  funext x
  by_cases hx : 0 ≤ x.1 ∧ 0 ≤ x.2
  · let q := (intervalIndex m x.1,intervalIndex m x.2)
    have hq : x ∈ gridSquare m q := ⟨mem_interval_index m hx.1,mem_interval_index m hx.2⟩
    rw [stepInput_on _ _ _ hq,stepInput_on _ _ _ (gridSquare_subset_parent m d q hq)]
    by_cases hi : q ∈ refineSupport d s
    · simp [stepCoeff,hi,(mem_refineSupport_iff ..).mp hi]
    · simp [stepCoeff,hi,mt (mem_refineSupport_iff ..).mpr hi]
  · rw [stepInput_off_quadrant _ _ _ hx,stepInput_off_quadrant _ _ _ hx]

/-- Adding zero coordinates embeds one finite support into a larger support. -/
theorem stepInput_extend (m : ℤ) {s t : Finset (ℕ × ℕ)} (hst : s ⊆ t) (v : s → ℝ) :
    stepInput m t (fun i => stepCoeff s i v) = stepInput m s v := by
  funext x
  by_cases hx : 0 ≤ x.1 ∧ 0 ≤ x.2
  · let q := (intervalIndex m x.1,intervalIndex m x.2)
    have hq : x ∈ gridSquare m q := ⟨mem_interval_index m hx.1,mem_interval_index m hx.2⟩
    rw [stepInput_on _ _ _ hq,stepInput_on _ _ _ hq]
    by_cases hi : q ∈ t
    · simp [stepCoeff,hi]
    · simp [stepCoeff,hi,mt (hst ·) hi]
  · rw [stepInput_off_quadrant _ _ _ hx,stepInput_off_quadrant _ _ _ hx]

/-- A real dyadic step function with only finitely many nonzero squares. -/
def IsDyadicStep (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ (m : ℤ) (s : Finset (ℕ × ℕ)) (v : s → ℝ), stepInput m s v = f

/-- Use a single atom level strictly below every scale in a finite truncation,
and a single finite set of square indices for all three inputs. -/
theorem common_step_grid (S : Finset ℤ) {F G H : ℝ × ℝ → ℝ}
    (hf : IsDyadicStep F) (hg : IsDyadicStep G) (hh : IsDyadicStep H) :
    ∃ (m : ℤ) (s : Finset (ℕ × ℕ)) (f g h : s → ℝ), (∀ k ∈ S, m < k) ∧
      stepInput m s f = F ∧ stepInput m s g = G ∧ stepInput m s h = H := by
  obtain ⟨i,I,f,rfl⟩ := hf
  obtain ⟨j,J,g,rfl⟩ := hg
  obtain ⟨k,L,h,rfl⟩ := hh
  obtain ⟨z,hz⟩ := S.finite_toSet.bddBelow
  let m := min (min i j) (min k (z-1))
  have lift (l : ℤ) (hl : m ≤ l) (s : Finset (ℕ × ℕ)) (v : s → ℝ) :
      ∃ (t : Finset (ℕ × ℕ)) (w : t → ℝ), stepInput m t w = stepInput l s v := by
    have eqn : m+((l-m).toNat:ℤ) = l := by omega
    exact ⟨_,_,(stepInput_refine m (l-m).toNat s v).trans (by rw [eqn])⟩
  obtain ⟨I',f',hf'⟩ := lift i (by dsimp [m]; omega) I f
  obtain ⟨J',g',hg'⟩ := lift j (by dsimp [m]; omega) J g
  obtain ⟨L',h',hh'⟩ := lift k (by dsimp [m]; omega) L h
  let s := I' ∪ J' ∪ L'
  refine ⟨m,s,_,_,_,?_,(stepInput_extend m (show I' ⊆ s from Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) f').trans hf',
    (stepInput_extend m (show J' ⊆ s from Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) g').trans hg',
    (stepInput_extend m (show L' ⊆ s from Finset.subset_union_right) h').trans hh'⟩
  intro t ht
  have hzt : z ≤ t := hz ht
  dsimp [m]; omega

end TimeFrequency.DyadicTriangularHilbert

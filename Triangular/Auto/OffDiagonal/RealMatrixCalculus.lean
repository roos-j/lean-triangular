module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise complexification of a real matrix as a real star-algebra homomorphism. -/
@[expose] noncomputable def ofRealStarAlgHom : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
  { (Algebra.ofId ℝ ℂ).mapMatrix with
    map_star' := fun A => by ext i j; simp [star_eq_conjTranspose] }

@[simp] theorem ofRealStarAlgHom_apply (A : Matrix ι ι ℝ) (i j : ι) :
    ofRealStarAlgHom A i j = (A i j : ℂ) := rfl

theorem IsHermitian.ofReal_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ofRealStarAlgHom (cfc f A) = cfc f (ofRealStarAlgHom A) :=
  ofRealStarAlgHom.map_cfc f A (A.finite_real_spectrum.continuousOn _)
    (continuous_id.matrix_map Complex.continuous_ofReal) hA.isSelfAdjoint
    (hA.isSelfAdjoint.map ofRealStarAlgHom)

theorem PosDef.ofReal {A : Matrix ι ι ℝ} (hA : A.PosDef) : (ofRealStarAlgHom A).PosDef := by
  have hn : 0 ≤ ofRealStarAlgHom A := map_nonneg ofRealStarAlgHom hA.posSemidef.nonneg
  exact (nonneg_iff_posSemidef.mp hn).posDef_iff_isUnit.mpr (hA.isUnit.map ofRealStarAlgHom)

@[simp] theorem trace_ofRealStarAlgHom (A : Matrix ι ι ℝ) :
    (ofRealStarAlgHom A).trace = (A.trace : ℂ) := by simp [trace, diag_apply]

end Matrix

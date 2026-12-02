module

public import TauCeti.Analysis.Matrix.FunctionalCalculus

public section

open scoped Matrix

namespace Matrix

/-- The trace of a spectral function vanishing at zero does not distinguish the
domain and range Gram matrices, even for rectangular operators. -/
theorem trace_cfc_conjTranspose_mul_eq {m n 𝕂 : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [RCLike 𝕂] (R : Matrix m n 𝕂)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (cfc f (Rᴴ * R)).trace = (cfc f (R * Rᴴ)).trace := by
  let g (x : ℝ) := f x / x
  have fac : (fun x ↦ x * g x) = f := by
    funext x
    by_cases hx : x = 0
    · simp [hx, hf]
    · exact mul_div_cancel₀ _ hx
  have hdom := isHermitian_conjTranspose_mul_self R
  have hran := isHermitian_mul_conjTranspose_self R
  have slide := hran.cfc_mul_eq_mul_cfc hdom (Matrix.mul_assoc R Rᴴ R) g
  rw [← fac, ← hdom.mul_cfc, ← hran.mul_cfc]
  calc
    _ = (Rᴴ * (cfc g (R * Rᴴ) * R)).trace := by rw [Matrix.mul_assoc, slide]
    _ = ((cfc g (R * Rᴴ) * R) * Rᴴ).trace := trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc, trace_mul_comm (cfc g _)]
end Matrix

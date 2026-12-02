/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris Roos
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!

# Definitions of the triangular Hilbert form and Fourier partial sums

-/

@[expose] public noncomputable section

namespace Triangular

open Topology Filter

/-- Truncated triangular Hilbert transform as a trilinear form -/
def T_trunc (F₀ F₁ F₂ : ℝ × ℝ → ℂ) (ε : ℝ) : ℂ :=
  ∫ p in {((x, y), z) : (ℝ × ℝ) × ℝ | ε < |x + y + z|},
    let ((x, y), z) := p
    F₀ (x, y) * F₁ (y, z) * F₂ (z, x) / (x + y + z : ℝ)

/-- Triangular Hilbert transform as a trilinear form, defined as the principal value of `T_trunc`.

**Note:** That the principal value limit exists for Schwartz functions is
the content of `Auto.tendsto_T_trunc`. -/
def T (F₀ F₁ F₂ : ℝ × ℝ → ℂ) : ℂ := limUnder (𝓝[>] 0) (T_trunc F₀ F₁ F₂)

/-- The partial sums of the Fourier series of a 1-periodic function. -/
def fourierPartialSum (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeffOn zero_lt_one f n * fourier n (x : UnitAddCircle)

open MeasureTheory Set
open scoped ENNReal BigOperators NNReal

/-- At a fixed level, the first two interval indices determine an admissible triple. -/
structure Tile where
  first : Nat
  second : Nat
  deriving DecidableEq

def Tile.third (q : Tile) : Nat := q.first ^^^ q.second

/-- Lebesgue measure on the nonnegative half-line, represented on the ambient real line. -/
def μ1 : Measure ℝ := volume.restrict (Ici 0)

/-- Each input is measured on the same coordinate plane. -/
def μ2 : Measure (ℝ × ℝ) := μ1.prod μ1

/-- Product measure on the three coordinates of the local form. -/
def μ3 : Measure (ℝ × ℝ × ℝ) := μ1.prod μ2

def interval (k : ℤ) (n : ℕ) : Set ℝ :=
  Ico ((2 : ℝ) ^ k * n) ((2 : ℝ) ^ k * (n + 1))

/-- The unnormalized Haar function, positive on the left half. -/
def haar (k : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  (interval (k - 1) (2 * n)).indicator 1 x -
    (interval (k - 1) (2 * n + 1)).indicator 1 x

variable {𝕂 : Type*} [RCLike 𝕂]

/-- Local triangular form at one admissible triple with increasing argument order on each edge. -/
def localForm (k : ℤ) (q : Tile) (F₀ F₁ F₂ : ℝ × ℝ → 𝕂) : 𝕂 :=
  (2 : ℝ) ^ (-k) • ∫ x : ℝ × ℝ × ℝ,
    (haar k q.first x.1 * haar k q.second x.2.1 * haar k q.third x.2.2) •
    (F₀ x.2 * F₁ (x.1, x.2.2) * F₂ (x.1, x.2.1))
    ∂μ3

/-- The extended nonnegative sum records divergence as infinity. -/
def absoluteForm (S : Finset ℤ) (F₀ F₁ F₂ : ℝ × ℝ → 𝕂) : ℝ≥0∞ :=
  ∑ k ∈ S, ∑' q : Tile, ‖localForm k q F₀ F₁ F₂‖ₑ

/-- Uniform dyadic triangular Hilbert form bound throughout the open Hölder range. -/
def DyadicTriangularHtLpBound : Prop :=
  ∀ p q r : ℝ, 1 < p → 1 < q → 1 < r → p⁻¹ + q⁻¹ + r⁻¹ = 1 →
    ∃ C : ℝ≥0, ∀ (𝕂 : Type) [RCLike 𝕂] (S : Finset ℤ) (F G H : ℝ × ℝ → 𝕂),
      absoluteForm S F G H ≤ (C : ℝ≥0∞) * eLpNorm F (.ofReal p) μ2 *
        eLpNorm G (.ofReal q) μ2 * eLpNorm H (.ofReal r) μ2

end Triangular

end

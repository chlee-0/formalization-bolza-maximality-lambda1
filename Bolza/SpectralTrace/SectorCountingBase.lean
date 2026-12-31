/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Order.WithBot
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Spectral slots for the twisted trace test

There is one slot per copy of the representation, including repeated eigenvalues. An empty slot is
`⊤` and has weight zero. With a nondecreasing enumeration, empty slots form a
terminal segment. The identification with any geometric spectrum is an input.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SectorCountingBase

open scoped BigOperators

/-- The nonnegative real or positive imaginary choice of `√(λ - 1/4)`. -/
def spectralParameter (eigenvalue : ℝ) : ℂ :=
  if (1 / 4 : ℝ) ≤ eigenvalue then (Real.sqrt (eigenvalue - 1 / 4) : ℂ)
  else (Real.sqrt (1 / 4 - eigenvalue) : ℂ) * Complex.I

/-- Only occupied slots contribute to the spectral trace. -/
def slotWeight (h : ℂ → ℝ) (v : WithTop ℝ) : ℝ :=
  v.recTopCoe 0 (fun eigenvalue => h (spectralParameter eigenvalue))

@[simp] theorem slotWeight_top (h : ℂ → ℝ) : slotWeight h ⊤ = 0 := rfl

@[simp] theorem slotWeight_coe (h : ℂ → ℝ) (eigenvalue : ℝ) :
    slotWeight h (eigenvalue : WithTop ℝ) = h (spectralParameter eigenvalue) := rfl

theorem slotWeight_nonneg {h : ℂ → ℝ}
    (hreal : ∀ x : ℝ, 0 ≤ h (x : ℂ))
    (himag : ∀ x : ℝ, 0 ≤ h ((x : ℂ) * Complex.I)) (v : WithTop ℝ) :
    0 ≤ slotWeight h v := by
  cases v with
  | top => exact le_rfl
  | coe eigenvalue =>
    change 0 ≤ h (spectralParameter eigenvalue)
    unfold spectralParameter
    split
    · exact hreal _
    · exact himag _

theorem le_slotWeight_of_le {h : ℂ → ℝ} {A c : ℝ} {v : WithTop ℝ}
    (hlower : ∀ eigenvalue : ℝ, eigenvalue ≤ A → c ≤ h (spectralParameter eigenvalue))
    (hv : v ≤ (A : WithTop ℝ)) : c ≤ slotWeight h v := by
  cases v with
  | top =>
    exact ((WithTop.coe_ne_top : (A : WithTop ℝ) ≠ ⊤) (top_unique hv)).elim
  | coe eigenvalue =>
    exact hlower eigenvalue (WithTop.coe_le_coe.mp hv)

theorem sum_slotWeight_le {h : ℂ → ℝ} {spectrum : ℕ → WithTop ℝ} {T : ℝ}
    (hreal : ∀ x : ℝ, 0 ≤ h (x : ℂ))
    (himag : ∀ x : ℝ, 0 ≤ h ((x : ℂ) * Complex.I))
    (htrace : HasSum (fun i => slotWeight h (spectrum i)) T) (s : Finset ℕ) :
    ∑ i ∈ s, slotWeight h (spectrum i) ≤ T := by
  rw [← htrace.tsum_eq]
  exact htrace.summable.sum_le_tsum s (fun i _ => slotWeight_nonneg hreal himag (spectrum i))

end Bolza.SpectralTrace.SectorCountingBase

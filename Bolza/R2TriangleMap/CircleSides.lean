/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.EdgeSides
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real endpoints and Euclidean radii for the two circular seams. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.CircleSides

open Complex
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2TriangleMap.EdgeSides

def radialRadius : ℝ := Real.sqrt (a ^ 2 + 1)

def radialEndpoint : ℝ := a - radialRadius

theorem radialRadius_pos : 0 < radialRadius := Real.sqrt_pos.mpr (by positivity)

private theorem normSq_shift (l : ℝ) (z : ℂ) :
    normSq (z - (l : ℂ)) = normSq z - 2 * l * z.re + l ^ 2 := by
  simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  ring

theorem radial_circle {w : ℍ} (hw : radial w = 0) :
    normSq ((w : ℂ) - (radialEndpoint : ℂ)) =
      (2 * radialRadius) * ((w : ℂ).re - radialEndpoint) := by
  have hR : radialRadius ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hc : modulusSq w - 1 = a * (2 * w.re) := by
    have he := congrArg (fun t : ℝ => a * t) (radial_eq hw)
    change a * ((Real.sqrt 2 - 1) * (modulusSq w - 1)) = a * (2 * w.re) at he
    rwa [← mul_assoc, a_mul_radial_factor, one_mul] at he
  rw [normSq_shift, radialEndpoint]
  change modulusSq w - 2 * (a - radialRadius) * w.re + (a - radialRadius) ^ 2 =
    (2 * radialRadius) * (w.re - (a - radialRadius))
  linear_combination hc - hR

theorem outer_circle {w : ℍ} (hw : outer w = 0) :
    normSq ((w : ℂ) - ((-u : ℝ) : ℂ)) = (2 * u) * ((w : ℂ).re - (-u)) := by
  have hc : u ^ 2 = modulusSq w := (outer_eq hw).symm
  rw [normSq_shift]
  change modulusSq w - 2 * (-u) * w.re + (-u) ^ 2 = (2 * u) * (w.re - (-u))
  linear_combination -hc

end Bolza.R2TriangleMap.CircleSides

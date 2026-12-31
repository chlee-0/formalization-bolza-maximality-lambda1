/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSlitCuffChart
import Bolza.G4TorusSidesDiskScale
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSlitNormalization

open Set Metric
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open G4TorusSidesSlitCuffChart (slitDomain)
open G4TorusSidesDiskScale (diskScale diskScale_mem_open)

private theorem four_pos : (0 : ℝ) < 4 := by norm_num

/-- Put a slit chart in the unit disk while preserving the sign of
the coordinate normal to the real axis. -/
theorem exists_slit_normalization (a : ℝ) :
    ∃ D : ℂ ≃ₜ ℂ, (∀ z ∈ slitDomain a, D z ∈ ball (0 : ℂ) 1) ∧
      ∀ z : ℂ, 4 * (D z).im = z.im := by
  let E := diskScale (a : ℂ) four_pos
  refine ⟨E.symm, ?_, ?_⟩
  · intro z hz
    have hre : (z - (a : ℂ)).re = z.re - a := by rw [Complex.sub_re, Complex.ofReal_re]
    have him : (z - (a : ℂ)).im = z.im := by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hx : z.re ∈ Ioo a (a + 1) := hz.1
    have hy : z.im ∈ Ioo (-2 : ℝ) 2 := hz.2
    have hx' : |z.re - a| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hBall : z ∈ ball (a : ℂ) 4 := by
      rw [mem_ball, dist_eq_norm]
      have hh := Complex.norm_le_abs_re_add_abs_im (z - (a : ℂ))
      rw [hre, him] at hh
      linarith [abs_lt.mpr hy]
    apply (diskScale_mem_open (z := (a : ℂ)) (w := E.symm z) four_pos).mp
    change E (E.symm z) ∈ ball (a : ℂ) 4
    rwa [E.apply_symm_apply]
  · intro z
    have he := congrArg Complex.im (E.apply_symm_apply z)
    change (((((4 : ℝ) : ℂ) * E.symm z) + (a : ℂ))).im = z.im at he
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using he

end Bolza.G4TorusSidesSlitNormalization

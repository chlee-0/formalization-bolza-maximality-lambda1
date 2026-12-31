/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestInverse
import Bolza.SpectralTrace.EllipticOrbitalCone
import Bolza.SpectralTrace.EllipticOrbitalProjective

/-! Express each nonidentity cone orbit integral in the Fourier variable. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapFormulaOrbital

open MeasureTheory Set
open scoped UpperHalfPlane
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ConvolutionLineTest (lineTest lineTest_even lineTest_eq_zero)
open ConvolutionLineTestInverse (k₂_eq_distanceProfile)
open ConvolutionLineTestSmooth (lineTest_contDiff)
open SigmaCapClassesElliptic
open SigmaCapClassesProfile (k₂)
open ThinPartAmbientCharts (action)

private theorem power_fixes (i : Fin 3) (n : ℕ) :
    letI := action orientedGroup
    coneRotation i ^ n • conePoint i = conePoint i := by
  letI := action orientedGroup
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, coneRotation_fixes i, ih]

theorem cone_integral (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) (hlt : n < coneOrder i) :
    letI := action orientedGroup
    (∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z))) =
      ((∫ x in Ioi (0 : ℝ), lineTest x *
        (Real.cosh (x / 2) / (Real.cosh x - Real.cos (2 * Real.pi * (n : ℝ) / (coneOrder i : ℝ))))
        : ℝ) : ℂ) := by
  letI := action orientedGroup
  have hne : coneRotation i ^ n ≠ 1 :=
    ellipticReps_ne_one (mem_ellipticReps.mpr ⟨i, n, hn, hlt, rfl⟩)
  have h := (EllipticOrbitalProjective.elliptic_orbital_oriented
    (M := 6 / 5) (by norm_num) lineTest_even lineTest_contDiff
    (fun _ hx => lineTest_eq_zero hx) (coneRotation i ^ n) (conePoint i) hne (power_fixes i n)).2
  rw [EllipticOrbitalCone.cone_alpha i n hn hlt] at h
  simpa only [k₂_eq_distanceProfile] using h

end Bolza.SpectralTrace.SigmaCapFormulaOrbital

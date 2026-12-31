/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile
import Bolza.SpectralTrace.SigmaEllipticUnfoldIdentityMeasure

/-! The identity term uses the area of the doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldIdentity

open MeasureTheory
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open SigmaCapClassesProfile (k₂)
open SigmaEllipticUnfoldIdentityMeasure (polygon_volume)

theorem identity_mass :
    (∫ _z in orientedFundamentalPolygon, k₂ 0) = k₂ 0 * ((Real.pi / 12 : ℝ) : ℂ) := by
  rw [setIntegral_const, Measure.real, polygon_volume, ENNReal.toReal_ofReal (by positivity)]
  rw [Complex.real_smul, mul_comm]

end Bolza.SpectralTrace.SigmaEllipticUnfoldIdentity

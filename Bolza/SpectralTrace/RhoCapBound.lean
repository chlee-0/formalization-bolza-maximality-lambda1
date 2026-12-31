/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoCapFormula
import Bolza.SpectralTrace.RhoCapNumerics
import Bolza.SpectralTrace.ShortDisplacement

/-! The geometric row-energy bound after excluding short hyperbolic terms. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapBound

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open SigmaCapClassesProfile (halfProfile)
open RhoCharacter (rhoChar)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

theorem cap_lt :
    letI := action orientedGroup
    (∫ z in orientedFundamentalPolygon, ∫ w in orientedFundamentalPolygon,
      ∑ i, ∑ j, ‖kernel rhoChar halfProfile z w i j‖ ^ 2) < 379 / 288 := by
  letI := action orientedGroup
  exact (RhoCapFormula.cap_formula_real ShortDisplacement.short_displacement_fixed).trans_lt
    RhoCapNumerics.cap_numeric

end Bolza.SpectralTrace.RhoCapBound

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.TheoryFirst.CompactConvolution
import Bolza.SpectralTrace.AbelDistanceSupport
import Bolza.SpectralTrace.AbelTriangularHalfTest
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic

/-! The radial self-convolution of the triangular half-test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesProfile

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open TauCeti.UpperHalfPlane (geodesicLine)
open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open TheoryFirst.CompactConvolution (convolution)

abbrev halfHeight : ℝ := 1 / (4 * (3 / 10 : ℝ) ^ 2)

abbrev halfRadius : ℝ := 2 * (3 / 10 : ℝ)

abbrev halfProfile : ℝ → ℂ := distanceProfile (triangular halfHeight halfRadius)

def k₂ (t : ℝ) : ℂ :=
  convolution volume halfProfile UpperHalfPlane.I (geodesicLine 1 |t|)

theorem height_nonneg : 0 ≤ halfHeight := by norm_num [halfHeight]

theorem radius_pos : 0 < halfRadius := by norm_num [halfRadius]

theorem halfProfile_cut {t : ℝ} (ht : halfRadius < t) : halfProfile t = 0 :=
  distanceProfile_eq_zero radius_pos.le (fun _ h => triangular_eq_zero h)
    (ht.le.trans (le_abs_self t))

end Bolza.SpectralTrace.SigmaCapClassesProfile

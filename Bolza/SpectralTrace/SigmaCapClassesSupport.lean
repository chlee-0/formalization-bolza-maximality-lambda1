/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesSupport

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero dist_geodesicLine)
open SigmaCapClassesProfile

theorem k₂_cut {t : ℝ} (ht : 6 / 5 < |t|) : k₂ t = 0 := by
  apply TheoryFirst.CompactConvolution.convolution_eq_zero_of_two_mul_lt volume halfProfile
    (fun _ h => halfProfile_cut h)
  have hd : dist UpperHalfPlane.I (geodesicLine 1 |t|) = |t| := by
    calc
      _ = dist (geodesicLine 1 0) (geodesicLine 1 |t|) := by rw [geodesicLine_zero, one_smul]
      _ = |t| := by rw [dist_geodesicLine, zero_sub, abs_neg, abs_abs]
  rw [hd, show 2 * halfRadius = (6 / 5 : ℝ) by norm_num [halfRadius]]
  exact ht

end Bolza.SpectralTrace.SigmaCapClassesSupport

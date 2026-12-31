/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftBase
import Bolza.WPNativeCoverMeasureTransport

/-! Pullback of native a.e. classes through the actual marked covering projection. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftMeasure

open MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SigmaLiftBase (nativeVolume)
open scoped UpperHalfPlane

theorem projection_quasiMeasurePreserving {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) :
    QuasiMeasurePreserving (geometry B).projection volume (nativeVolume B) := by
  let G := geometry B
  change QuasiMeasurePreserving G.projection volume
    (LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient)
  exact WPNativeCoverMeasureTransport.quasi_measure_preserving G.group G.disjoint
    G.projection G.quotient G.projection_eq G.metric G.localDiffeo G.pullback

end Bolza.SpectralTrace.SigmaLiftMeasure

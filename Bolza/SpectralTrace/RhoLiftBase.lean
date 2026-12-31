/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftBase

/-! Real rho-intertwiners into the native surface L² space. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftBase

open GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeDeckLiftVolume (deck_measurePreserving)
open NativeSectorEquivarianceL2 (inversePullback)
open NativeOctahedralRowsRepresentation (rho)
open SigmaLiftBase (nativeVolume)
open scoped UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

abbrev Intertwiner :=
  Representation.IntertwiningMap ((rho B).comp reduceDeck)
    (inversePullback (nativeVolume B) (curveDeckAction B) (deck_measurePreserving B) ℝ)

def lift (T : Intertwiner B) (z : ℍ) (i : Fin 3) : ℂ :=
  (T (Pi.basisFun ℝ (Fin 3) i)) ((geometry B).projection z)

end Bolza.SpectralTrace.RhoLiftBase

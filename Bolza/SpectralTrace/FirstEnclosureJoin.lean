/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedTraceEnclosure
import Bolza.SpectralTrace.WitnessSpectralTransport

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstEnclosureJoin

open KYBall.MarkedFrameTypes (markedGeometry)
open WPNativeBolzaEvaluation (Geometry)
open BolzaSpectralInput (lambdaB lower upper)

/-- The checked enclosure on the marked surface applies to the first
eigenvalue of every actual Bolza witness and its full weak operator. -/
theorem first_enclosure (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    lower ≤ lambdaB G A ∧ lambdaB G A ≤ upper := by
  let B := ThinPartAmbientL2.canonicalCover markedGeometry.group markedGeometry.disjoint
  rw [(WitnessSpectralTransport.spectral_eq G markedGeometry A B).1]
  exact KYBall.MarkedTraceEnclosure.first_enclosure B

#print axioms first_enclosure

end Bolza.SpectralTrace.FirstEnclosureJoin

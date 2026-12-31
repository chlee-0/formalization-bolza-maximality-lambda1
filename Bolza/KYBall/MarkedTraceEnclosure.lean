/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FirstEnclosureSector
import Bolza.KYBall.MarkedFirstData
import Bolza.KYBall.MarkedFrameTypes
import Bolza.SpectralTrace.FirstMultiplicityJoin

/-! The marked first enclosure from the counted multiplicity,
the rotation gap and the native residual estimate. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.MarkedTraceEnclosure

open MarkedFrameTypes (markedGeometry)
open BolzaSpectralInput (lambdaB lower upper)

theorem first_enclosure (A : ThinPartAmbientL2.Cover markedGeometry.group markedGeometry.disjoint) :
    lower ≤ lambdaB markedGeometry A ∧ lambdaB markedGeometry A ≤ upper :=
  FirstEnclosureSector.first_enclosure_of_gap_of_finrank markedGeometry A
    (SpectralTrace.FirstMultiplicityJoin.marked_first_triple A).1
    (MarkedFirstData.native_gap A (SpectralTrace.NativeSixthSlot.sixth_slot_gt markedGeometry A))

end Bolza.KYBall.MarkedTraceEnclosure

set_option pp.fullNames true in
#print axioms Bolza.KYBall.MarkedTraceEnclosure.first_enclosure

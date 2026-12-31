/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedFrameTypes
import Bolza.PaperSkeleton.Reference

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.MarkedWitness

open KYBall.MarkedFrameTypes (markedGeometry)
open SpectralTrace.SigmaLiftBase (markedComparison)

/-- The native Bolza reference in the marking used by the KY rotation frame. -/
def witness : Reference.BolzaWitness :=
  ⟨markedGeometry, le_of_eq (R2FMetricTransport.geometry_group_eq markedComparison)⟩

end Bolza.PaperSkeleton.KYGlobal.MarkedWitness

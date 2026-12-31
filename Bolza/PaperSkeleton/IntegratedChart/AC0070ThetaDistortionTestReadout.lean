/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22PhysicalComparison

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestReadout

open KYFiniteReplay.Order22PhysicalComparison (tests)
open PaperSkeleton.Theta (Point)
open LengthMap (lengthEnergy)

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem test_lengthEnergy (p : Point) : tests.lengthEnergy p = lengthEnergy p.lengths.val :=
  rfl

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestReadout

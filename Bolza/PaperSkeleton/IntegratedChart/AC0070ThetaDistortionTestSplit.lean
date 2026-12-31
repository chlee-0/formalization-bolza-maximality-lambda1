/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22PhysicalComparison

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestSplit

open KYFiniteReplay.Order22PhysicalComparison (tests)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.KYGlobal.ShortestMatching (distortionTest)
open PaperSkeleton.WPLeaf (bolzaRatio)
open scoped BigOperators

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem distortionTest_eq (p : Point) :
    distortionTest tests p =
      tests.lengthEnergy p + 8 * (∑ i, (p.ratios i - bolzaRatio) ^ 2) - 1 / 12 :=
  rfl

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestSplit

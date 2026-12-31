/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AhlforsTop
import Bolza.KYBall.AreaNormalizationReference
import Bolza.PaperSkeleton.GenusExhaustion
import Bolza.PaperSkeleton.KYGlobal.MarkedWitness
import Bolza.PaperSkeleton.LocalQualitative
import Bolza.PaperSkeleton.BolzaFN.Fiber.ReferenceArea

/-! The qualitative KY comparison at the fixed marked Bolza witness. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.LocalQualitative

open Model Reference HarmonicModel Local
open LocalMaxTopComponents (RealizedMember)
open KYGlobal.MarkedWitness (witness)
open KYBall
open KYBall.MarkedFrameTypes (markedGeometry Intertwiner Realizes)
open LocalMaxChartNorm (Coefficients)
open LocalMaxChartMarked (Marked markedTopology)
open scoped Topology

local instance chartMarkedTopology : TopologicalSpace Marked := markedTopology

theorem bolza_genus : HasGenus (surface witness) 2 :=
  GenusExhaustion.hasGenusTwo_of_area_eq_four_pi (surface witness)
    ((BolzaFN.Fiber.reference_area_eq_atlas witness).trans
      (AreaNormalizationReference.atlas_area_four_pi witness.geometry witness.cover witness.systoleInput))

private abbrev bolzaPoint : GenusTwo :=
  ⟨surface witness, bolza_genus⟩

/-- Strict local maximality at Bolza in the supplied moduli topology,
using the qualitative neighborhood from the marked Ahlfors chart. -/
theorem strict_local_of_marked_chart [TopologicalSpace ModuliPoint]
    (chart : HarmonicChart witness)
    (e : OpenPartialHomeomorph Coefficients Marked)
    (he : LocalMaxChart.AhlforsLocalChart markedGeometry witness.systoleInput e)
    (hBounds : ∀ (T : Intertwiner) (P : Inputs.Frame markedGeometry witness.cover) (a : ℝ),
      T ≠ 0 → a ≠ 0 → Realizes witness.cover T P a → Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P))
    {chartRadius : ℝ} (hchartRadius : 0 < chartRadius)
    (agreement : ∀ (F : WPNativeBeltramiComplex.fields witness.geometry.rho),
      0 < HarmonicModel.wpNorm witness F → HarmonicModel.wpNorm witness F < chartRadius →
      ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (o : MemberOrientation witness M),
        OrientedIsometric (chart.member F).val (memberSurface witness M o))
    (center : moduliPoint (chart.member 0) = moduliPoint bolzaPoint)
    (image : ∀ r : ℝ, 0 < r → r ≤ chartRadius →
      (moduliPoint ∘ chart.member) '' {F | HarmonicModel.wpNorm witness F < r} ∈ 𝓝 (moduliPoint bolzaPoint)) :
    StrictLocal bolzaPoint :=
  _root_.Bolza.PaperSkeleton.LocalQualitative.strict_local_of_lqual witness chart
    (bolza_genus)
    (AhlforsTop.lqual_of_chart witness.cover witness.systoleInput e he hBounds)
    hchartRadius agreement center image

/-- Strict local maximality from the marked chart and one frame with KY bounds. -/
theorem strict_local_of_marked_chart_of_inputs [TopologicalSpace ModuliPoint]
    (chart : HarmonicChart witness)
    (e : OpenPartialHomeomorph Coefficients Marked)
    (he : LocalMaxChart.AhlforsLocalChart markedGeometry witness.systoleInput e)
    (inputs : Inputs.KYInputs markedGeometry witness.cover)
    {chartRadius : ℝ} (hchartRadius : 0 < chartRadius)
    (agreement : ∀ (F : WPNativeBeltramiComplex.fields witness.geometry.rho),
      0 < HarmonicModel.wpNorm witness F → HarmonicModel.wpNorm witness F < chartRadius →
      ∃ (M : RealizedMember witness.geometry witness.systoleInput F) (o : MemberOrientation witness M),
        OrientedIsometric (chart.member F).val (memberSurface witness M o))
    (center : moduliPoint (chart.member 0) = moduliPoint bolzaPoint)
    (image : ∀ r : ℝ, 0 < r → r ≤ chartRadius →
      (moduliPoint ∘ chart.member) '' {F | HarmonicModel.wpNorm witness F < r} ∈ 𝓝 (moduliPoint bolzaPoint)) :
    StrictLocal bolzaPoint :=
  _root_.Bolza.PaperSkeleton.LocalQualitative.strict_local_of_lqual witness chart
    (bolza_genus)
    (AhlforsTop.lqual_of_chart_of_inputs witness.cover witness.systoleInput e he inputs)
    hchartRadius agreement center image

end Bolza.PaperSkeleton.KYGlobal.LocalQualitative

#print axioms Bolza.PaperSkeleton.KYGlobal.LocalQualitative.strict_local_of_marked_chart
#print axioms Bolza.PaperSkeleton.KYGlobal.LocalQualitative.strict_local_of_marked_chart_of_inputs

#print axioms Bolza.PaperSkeleton.KYGlobal.LocalQualitative.bolza_genus

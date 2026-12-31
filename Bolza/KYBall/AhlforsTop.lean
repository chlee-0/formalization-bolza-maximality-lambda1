/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CoordinateTop
import Bolza.LocalMaxChart

/-! The germ of the actual marked Ahlfors chart supplies the family for the
qualitative KY comparison. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.AhlforsTop

open WPNativeBolzaEvaluation LocalMaxTopComponents LocalMaxTop
open LocalMaxChartNorm LocalMaxChartMarked
open MarkedFrameTypes FrameRealizeColumns

local instance chartMarkedTopology : TopologicalSpace Marked := markedTopology

/-- The member realization supplied by the chart holds on a smaller closed
coefficient ball contained in its open source. -/
theorem family_of_chart (G : Geometry) (hS : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked)
    (he : LocalMaxChart.AhlforsLocalChart G hS e) :
    ∃ R : ℝ, 0 < R ∧ FamilyRealization G hS R := by
  obtain ⟨r, hr, hcap, hball⟩ := LocalMaxChart.exists_wpBall_in_chart G hS e he
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro t x y ht htr hu
  have hlt : t < r := htr.trans_lt (half_lt_self hr)
  obtain ⟨hs, m, _⟩ :=
    LocalMaxChart.coverage_along_direction G hS e he hcap hball x y t ht hlt hu
  exact ⟨hs, ⟨m⟩⟩

/-- The marked chart supplies the common family for a frame with KY bounds. -/
theorem lqual_of_chart_of_inputs (A : Cover) (hS : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked)
    (he : LocalMaxChart.AhlforsLocalChart markedGeometry hS e)
    (inputs : Inputs.KYInputs markedGeometry A) :
    LQual markedGeometry A hS :=
  CoordinateTop.lqual_of_marked_inputs A hS inputs (family_of_chart markedGeometry hS e he)

/-- Compare with the actual Bolza eigenvalue on one common coefficient
neighborhood using the chart realization and the signed KY frame bounds. -/
theorem lqual_of_chart (A : Cover) (hS : S_B)
    (e : OpenPartialHomeomorph Coefficients Marked)
    (he : LocalMaxChart.AhlforsLocalChart markedGeometry hS e)
    (hBounds : ∀ (T : Intertwiner) (P : Inputs.Frame markedGeometry A) (a : ℝ),
      T ≠ 0 → a ≠ 0 → Realizes A T P a → Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P)) :
    LQual markedGeometry A hS :=
  CoordinateTop.lqual_of_marked_coordinates A hS hBounds (family_of_chart markedGeometry hS e he)

end Bolza.KYBall.AhlforsTop

#print axioms Bolza.KYBall.AhlforsTop.family_of_chart
#print axioms Bolza.KYBall.AhlforsTop.lqual_of_chart
#print axioms Bolza.KYBall.AhlforsTop.lqual_of_chart_of_inputs

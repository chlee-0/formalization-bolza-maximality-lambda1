/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Uniqueness
public import Bolza.HyperbolicPants.Gluing

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamCuffHalfLengths

open HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness
open HyperbolicPants.Gluing

private theorem cuff_lengths_eq_of_seams_eq (H J : RightAngledHexagon)
    (hseams : ∀ i : Fin 3, H.length (seamIndex i) = J.length (seamIndex i))
    (i : Fin 3) : H.length (cuffIndex i) = J.length (cuffIndex i) := by
  fin_cases i
  · exact odd_length_eq H J 5 (hseams 2) (hseams 0) (hseams 1)
  · exact odd_length_eq H J 1 (hseams 0) (hseams 1) (hseams 2)
  · exact odd_length_eq H J 3 (hseams 1) (hseams 2) (hseams 0)

/-- Once the two actual hexagons are labelled, their common seam lengths
determine the remaining three lengths. The two sides over each cuff
contribute its total length, so each contributes exactly half. -/
theorem cuff_half_lengths_of_common_seams (H J : RightAngledHexagon) (L : Fin 3 → ℝ)
    (hseams : ∀ i : Fin 3, H.length (seamIndex i) = J.length (seamIndex i))
    (hperimeter : ∀ i : Fin 3, H.length (cuffIndex i) + J.length (cuffIndex i) = L i) :
    ∀ i : Fin 3, H.length (cuffIndex i) = L i / 2 ∧ J.length (cuffIndex i) = L i / 2 := by
  intro i
  have h := cuff_lengths_eq_of_seams_eq H J hseams i
  exact ⟨by linarith only [h, hperimeter i], by linarith only [h, hperimeter i]⟩

end Bolza.PaperSkeleton.MetricPants.SeamCuffHalfLengths

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SharedSeamAxis

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LiftedSeamCrossing

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LiftedSupports MetricPants.IncidentCrosscuts MetricPants.LiftedAffineSegments
open MetricPants.SeamLiftData MetricPants.SeamProjection MetricPants.SharedSeamAxis

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : UpperHalfPlane}

def referencePath (S : SeamLift A b z) : C(unitInterval, UpperHalfPlane) :=
  ⟨fun t => (S.reference t).val, continuous_subtypeVal.comp S.reference.continuous⟩

private theorem four_axes_pairwise (S T : SeamLift A b z)
    (hS : S.startAxis.axis ≠ S.endAxis.axis) (hT : T.startAxis.axis ≠ T.endAxis.axis)
    (h₀ : S.startAxis.axis ≠ T.startAxis.axis) (h₁ : S.startAxis.axis ≠ T.endAxis.axis)
    (h₂ : S.endAxis.axis ≠ T.startAxis.axis) (h₃ : S.endAxis.axis ≠ T.endAxis.axis) :
    Pairwise fun i j : Fin 4 =>
      (![S.startAxis, S.endAxis, T.startAxis, T.endAxis] i).axis ≠
        (![S.startAxis, S.endAxis, T.startAxis, T.endAxis] j).axis := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
  | exact False.elim (hij rfl)
  | exact hS
  | exact Ne.symm hS
  | exact hT
  | exact Ne.symm hT
  | exact h₀
  | exact Ne.symm h₀
  | exact h₁
  | exact Ne.symm h₁
  | exact h₂
  | exact Ne.symm h₂
  | exact h₃
  | exact Ne.symm h₃

private theorem interior_intersection_crosses_references (S T : SeamLift A b z)
    (hz : X.val.projection z ∈ D.side b)
    (hS : S.startAxis.axis ≠ S.endAxis.axis) (hT : T.startAxis.axis ≠ T.endAxis.axis)
    (h₀ : S.startAxis.axis ≠ T.startAxis.axis) (h₁ : S.startAxis.axis ≠ T.endAxis.axis)
    (h₂ : S.endAxis.axis ≠ T.startAxis.axis) (h₃ : S.endAxis.axis ≠ T.endAxis.axis)
    (hSi : Function.Injective (referencePath S)) (hTi : Function.Injective (referencePath T))
    {w : UpperHalfPlane} (hw : w ∈ piece X.val (D.side b) z)
    (hwS : w ∈ S.line.carrier) (hwT : w ∈ T.line.carrier) :
    (range (referencePath S) ∩ range (referencePath T)).Nonempty := by
  let W : Fin 4 → BoundaryLift A b z := ![S.startAxis, S.endAxis, T.startAxis, T.endAxis]
  let p : Fin 4 → UpperHalfPlane := ![(S.segment 0).val, (S.segment 1).val,
    (T.segment 0).val, (T.segment 1).val]
  have hp (i : Fin 4) : p i ∈ (W i).axis := by
    fin_cases i
    · exact S.segment_start
    · exact S.segment_end
    · exact T.segment_start
    · exact T.segment_end
  have hcS := interior_point_in_open_chord S.startAxis S.endAxis S.startLine S.endLine S.line
    S.start_carrier S.end_carrier hz hS S.segment_start S.segment_end
    (S.segment_on_line 0) (S.segment_on_line 1) hwS hw
  have hcT := interior_point_in_open_chord T.startAxis T.endAxis T.startLine T.endLine T.line
    T.start_carrier T.end_carrier hz hT T.segment_start T.segment_end
    (T.segment_on_line 0) (T.segment_on_line 1) hwT hw
  exact incident_crosscuts_intersect W (four_axes_pairwise S T hS hT h₀ h₁ h₂ h₃) hz p hp
    ⟨_, hcS, hcT⟩ (referencePath S) (referencePath T) hSi hTi
    S.reference_start S.reference_end T.reference_start T.reference_end
    S.reference_proper T.reference_proper

private theorem endpoint_intersection_impossible (S T : SeamLift A b z)
    (h₀ : S.startAxis.axis ≠ T.startAxis.axis) (h₁ : S.startAxis.axis ≠ T.endAxis.axis)
    (h₂ : S.endAxis.axis ≠ T.startAxis.axis) (h₃ : S.endAxis.axis ≠ T.endAxis.axis)
    (s t : unitInterval) (he : (S.segment s).val = (T.segment t).val)
    (hw : (S.segment s).val ∉ piece X.val (D.side b) z) : False := by
  have hs (h : s ∈ Ioo (0 : unitInterval) 1) : False := hw (S.segment_proper s h)
  have ht (h : t ∈ Ioo (0 : unitInterval) 1) : False := hw (he.symm ▸ T.segment_proper t h)
  rcases parameter_cases s with rfl | rfl | hi
  · rcases parameter_cases t with rfl | rfl | hj
    · exact h₀ (axes_eq_of_common_point S.startAxis T.startAxis S.segment_start (he.symm ▸ T.segment_start))
    · exact h₁ (axes_eq_of_common_point S.startAxis T.endAxis S.segment_start (he.symm ▸ T.segment_end))
    · exact ht hj
  · rcases parameter_cases t with rfl | rfl | hj
    · exact h₂ (axes_eq_of_common_point S.endAxis T.startAxis S.segment_end (he.symm ▸ T.segment_start))
    · exact h₃ (axes_eq_of_common_point S.endAxis T.endAxis S.segment_end (he.symm ▸ T.segment_end))
    · exact ht hj
  · exact hs hi

/-- Straightening two disjoint lifted arcs cannot create an intersection
when the start axes may agree and the other axes are distinct. -/
theorem lifted_seams_ne (S T : SeamLift A b z) (hz : X.val.projection z ∈ D.side b)
    (hS : S.startAxis.axis ≠ S.endAxis.axis) (hT : T.startAxis.axis ≠ T.endAxis.axis)
    (h₁ : S.startAxis.axis ≠ T.endAxis.axis) (h₂ : S.endAxis.axis ≠ T.startAxis.axis)
    (h₃ : S.endAxis.axis ≠ T.endAxis.axis)
    (hSi : Function.Injective (referencePath S)) (hTi : Function.Injective (referencePath T))
    (hd : Disjoint (range (referencePath S)) (range (referencePath T))) (s t : unitInterval) :
    (S.segment s).val ≠ (T.segment t).val := by
  intro he
  have hwS := S.segment_on_line s
  have hwT : (S.segment s).val ∈ T.line.carrier := he.symm ▸ T.segment_on_line t
  by_cases h₀ : S.startAxis.axis = T.startAxis.axis
  · exact disjoint_left.mp (shared_axis_perpendiculars_disjoint S T hz h₀ hS h₁ h₃) hwS hwT
  by_cases hw : (S.segment s).val ∈ piece X.val (D.side b) z
  · obtain ⟨w, hws, hwt⟩ :=
      interior_intersection_crosses_references S T hz hS hT h₀ h₁ h₂ h₃ hSi hTi hw hwS hwT
    exact disjoint_left.mp hd hws hwt
  · exact endpoint_intersection_impossible S T h₀ h₁ h₂ h₃ s t he hw

end Bolza.PaperSkeleton.MetricPants.LiftedSeamCrossing

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamLiftData

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SharedSeamAxis

open Set Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Perpendicular
open HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoordinates
open MetricPants.ActualCollars MetricPants.BoundaryOrbits
open MetricPants.LiftedSupports MetricPants.SeamLiftData MetricPants.LorentzLineMotion
open MetricPants.SupportingChordCrossing ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem transverse_point (L P : GeodesicLine) {x : ℍ}
    (hx : x ∈ L.carrier) (hxP : x ∈ P.carrier) (h : P.Perpendicular L) :
    ∃ p : ℍ, p ∉ P.carrier := by
  obtain ⟨G, hG, _, hline, _⟩ := geodesicLine_parametrization L
  have hLP : L.Perpendicular P := (HyperbolicPolygons.Coordinates.form_comm _ _).trans h
  have hnot (t : ℝ) (ht : G t ≠ x) : G t ∉ P.carrier := by
    intro hmem
    have hGL : G t ∈ L.carrier := hline ▸ mem_range_self t
    exact ht (perpendicular_intersection_unique L P hLP hx hxP hGL hmem)
  by_cases h₀ : G 0 = x
  · exact ⟨G 1, hnot 1 (fun he => one_ne_zero (hG.injective (he.trans h₀.symm)))⟩
  · exact ⟨G 0, hnot 0 h₀⟩

private theorem collinear_parameter (P : GeodesicLine) {x y v : ℍ}
    (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) (hv : v ∈ P.carrier) (hne : x ≠ y)
    (hout : ∃ p : ℍ, p ∉ P.carrier) :
    ∃ t : ℝ, affinePoint (coordinates x) (coordinates y) t = coordinates v := by
  obtain ⟨p, hp⟩ := hout
  have h := det_mul_score P hx hy v p
  rw [score_eq_zero P hv, mul_zero] at h
  exact affinePoint_of_orient_zero (fun he => hne (coordinates_injective he))
    ((mul_eq_zero.mp h).resolve_right (fun he => hp ((carrier_iff_equation P p).mpr he)))

private theorem no_third_axis_on_perpendicular
    (U V W : BoundaryLift A b z) (L M N P : GeodesicLine)
    (hL : L.carrier = U.axis) (hM : M.carrier = V.axis) (hN : N.carrier = W.axis)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    (hUW : U.axis ≠ W.axis) (hVW : V.axis ≠ W.axis)
    {x y v : ℍ} (hx : x ∈ U.axis) (hy : y ∈ V.axis) (hv : v ∈ W.axis)
    (hxP : x ∈ P.carrier) (hyP : y ∈ P.carrier) (hvP : v ∈ P.carrier) (hPL : P.Perpendicular L) : False := by
  have hne : x ≠ y := fun h => hUV (axes_eq_of_common_point U V hx (h.symm ▸ hy))
  have hxL : x ∈ L.carrier := hL.symm ▸ hx
  obtain ⟨t, ht⟩ := collinear_parameter P hxP hyP hvP hne (transverse_point L P hxL hxP hPL)
  have hx₀ : orientedScore z L (coordinates x) = 0 := orientedScore_zero z L hxL
  have hy₀ : orientedScore z M (coordinates y) = 0 := orientedScore_zero z M (hM.symm ▸ hy)
  have hv₀ : orientedScore z N (coordinates v) = 0 := orientedScore_zero z N (hN.symm ▸ hv)
  have h₀ := orientedScore_affine z L (coordinates x) (coordinates y) t
  have h₁ := orientedScore_affine z M (coordinates x) (coordinates y) t
  have h₂ := orientedScore_affine z N (coordinates x) (coordinates y) t
  rw [ht, hx₀, mul_zero, zero_add] at h₀
  rw [ht, hy₀, mul_zero, add_zero] at h₁
  rw [ht, hv₀] at h₂
  have ht₀ : 0 < t := pos_of_mul_pos_left
    (h₀ ▸ orientedScore_pos_on_other_axis U W L hL hz hUW hv)
    (orientedScore_pos_on_other_axis U V L hL hz hUV hy).le
  have ht₁ : 0 < 1 - t := pos_of_mul_pos_left
    (h₁ ▸ orientedScore_pos_on_other_axis V W M hM hz hVW hv)
    (orientedScore_pos_on_other_axis V U M hM hz (Ne.symm hUV) hx).le
  have hxpos := orientedScore_pos_on_other_axis W U N hN hz (Ne.symm hUW) hx
  have hypos := orientedScore_pos_on_other_axis W V N hN hz (Ne.symm hVW) hy
  exact (not_lt_of_ge h₂.ge) (add_pos (mul_pos ht₁ hxpos) (mul_pos ht₀ hypos))

/-- Two seam lines perpendicular to a common incident cuff axis and ending
on distinct other incident axes are disjoint, including at the cuff. -/
theorem shared_axis_perpendiculars_disjoint (S T : SeamLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hstart : S.startAxis.axis = T.startAxis.axis)
    (hS : S.startAxis.axis ≠ S.endAxis.axis) (hT : S.startAxis.axis ≠ T.endAxis.axis)
    (hend : S.endAxis.axis ≠ T.endAxis.axis) : Disjoint S.line.carrier T.line.carrier := by
  apply disjoint_left.mpr
  intro w hw hw'
  have hcar : S.startLine.carrier = T.startLine.carrier :=
    S.start_carrier.trans (hstart.trans T.start_carrier.symm)
  have hTperp := perpendicular_of_same_carrier S.startLine T.startLine T.line hcar T.start_perp
  have hx : (S.segment 0).val ∈ S.startLine.carrier := S.start_carrier.symm ▸ S.segment_start
  have he := perpendiculars_eq_of_intersection S.startLine S.line T.line S.start_perp hTperp
    hx (S.segment_on_line 0) hw hw'
  exact no_third_axis_on_perpendicular S.startAxis S.endAxis T.endAxis S.startLine S.endLine
    T.endLine S.line S.start_carrier S.end_carrier T.end_carrier hz hS hT hend
    S.segment_start S.segment_end T.segment_end (S.segment_on_line 0) (S.segment_on_line 1)
    (he.symm ▸ T.segment_on_line 1) S.start_perp

end Bolza.PaperSkeleton.MetricPants.SharedSeamAxis

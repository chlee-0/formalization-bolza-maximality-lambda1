/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSupports
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.IncidentSeamChords

open Set Topology Model Theta
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoordinates
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LiftedSupports MetricPants.LiftedPieceConvex MetricPants.SupportingChordCrossing
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem line_points_collinear (P : GeodesicLine) {p q w : ℍ}
    (hp : p ∈ P.carrier) (hq : q ∈ P.carrier) (hw : w ∈ P.carrier) :
    orient (coordinates p) (coordinates q) (coordinates w) = 0 := by
  let a := 2 * P.outward.1
  let c := P.outward.2.1 - P.outward.2.2
  let d := P.outward.2.1 + P.outward.2.2
  have he (v : ℍ) (hv : v ∈ P.carrier) :
      a * (coordinates v).1 + c * (coordinates v).2 - d = 0 := score_eq_zero P hv
  have h₀ := he p hp
  have h₁ := he q hq
  have h₂ := he w hw
  by_cases hc : c = 0
  · have ha : a ≠ 0 := by
      intro h
      have hn₁ : P.outward.1 = 0 := by dsimp [a] at h; linarith only [h]
      have hn₂ : P.outward.2.1 = P.outward.2.2 := sub_eq_zero.mp hc
      have hu : P.outward.1 * P.outward.1 + P.outward.2.1 * P.outward.2.1 -
          P.outward.2.2 * P.outward.2.2 = 1 := P.unit
      rw [hn₁, hn₂] at hu
      linarith only [hu]
    rw [hc, zero_mul, add_zero] at h₀ h₁ h₂
    have hx : (coordinates q).1 = (coordinates p).1 :=
      mul_left_cancel₀ ha (by linarith only [h₀, h₁])
    have hy : (coordinates w).1 = (coordinates p).1 :=
      mul_left_cancel₀ ha (by linarith only [h₀, h₂])
    simp only [orient, hx, hy, sub_self, zero_mul, mul_zero, sub_zero]
  · have h : c * orient (coordinates p) (coordinates q) (coordinates w) = 0 := by
      unfold orient
      linear_combination ((coordinates q).1 - (coordinates p).1) * (h₂ - h₀) -
        ((coordinates w).1 - (coordinates p).1) * (h₁ - h₀)
    exact (mul_eq_zero.mp h).resolve_left hc

theorem pathPoint_mem_line (P : GeodesicLine) {p q : ℍ}
    (hp : p ∈ P.carrier) (hq : q ∈ P.carrier) (t : unitInterval) :
    pathPoint p q t ∈ P.carrier := by
  apply (carrier_iff_equation P _).mpr
  change affineScore P (coordinates (pathPoint p q t)) = 0
  rw [coordinates_pathPoint, score_affine_two, score_eq_zero P hp, score_eq_zero P hq,
    mul_zero, mul_zero, add_zero]

private theorem pathPoint_mem_piece_closure (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis) {p q : ℍ}
    (hp : p ∈ U.axis) (hq : q ∈ V.axis) (t : unitInterval) :
    pathPoint p q t ∈ closure (piece X.val (D.side b) z) := by
  by_cases ht₀ : t.val = 0
  · have ht : t = 0 := Subtype.ext ht₀
    have h : pathPoint p q t = p := ht.symm ▸ pathPoint_start p q
    exact h.symm ▸ (U.incident hp).1
  by_cases ht₁ : t.val = 1
  · have ht : t = 1 := Subtype.ext ht₁
    have h : pathPoint p q t = q := ht.symm ▸ pathPoint_end p q
    exact h.symm ▸ (V.incident hq).1
  exact subset_closure (open_segment_of_distinct_axes U V hz hUV hp hq t
    (lt_of_le_of_ne t.property.1 (Ne.symm ht₀)) (lt_of_le_of_ne t.property.2 ht₁))

private theorem parameter_between_of_support (U V : BoundaryLift A b z)
    (L M : GeodesicLine) (hL : L.carrier = U.axis) (hM : M.carrier = V.axis)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    {p q w : ℍ} (hp : p ∈ U.axis) (hq : q ∈ V.axis)
    (hw : w ∈ closure (piece X.val (D.side b) z))
    {t : ℝ} (he : affinePoint (coordinates p) (coordinates q) t = coordinates w) :
    t ∈ Icc (0 : ℝ) 1 := by
  have hs₀ : orientedScore z L (coordinates p) = 0 := orientedScore_zero z L (hL.symm ▸ hp)
  have hs₁ : orientedScore z M (coordinates q) = 0 := orientedScore_zero z M (hM.symm ▸ hq)
  have ht₀ := orientedScore_affine z L (coordinates p) (coordinates q) t
  have ht₁ := orientedScore_affine z M (coordinates p) (coordinates q) t
  rw [he, hs₀, mul_zero, zero_add] at ht₀
  rw [he, hs₁, mul_zero, add_zero] at ht₁
  have ha := orientedScore_pos_on_other_axis U V L hL hz hUV hq
  have hb := orientedScore_pos_on_other_axis V U M hM hz (Ne.symm hUV) hp
  exact ⟨(mul_nonneg_iff_of_pos_right ha).mp (ht₀ ▸ orientedScore_nonneg U L hL hz hw),
    sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hb).mp (ht₁ ▸ orientedScore_nonneg V M hM hz hw))⟩

/-- A lifted seam line meets the closed pant in precisely the closed
segment between its feet. The two supporting cuff axes give both
bounds on the affine parameter. -/
theorem closed_piece_inter_seam (U V : BoundaryLift A b z)
    (L M P : GeodesicLine) (hL : L.carrier = U.axis) (hM : M.carrier = V.axis)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    {p q : ℍ} (hp : p ∈ U.axis) (hq : q ∈ V.axis) (hpP : p ∈ P.carrier) (hqP : q ∈ P.carrier) :
    closure (piece X.val (D.side b) z) ∩ P.carrier = range (pathPoint p q) := by
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨hw, hwP⟩
    have hn : coordinates p ≠ coordinates q := by
      intro he
      have hpq := coordinates_injective he
      exact hUV (axes_eq_of_common_point U V hp (hpq.symm ▸ hq))
    obtain ⟨t, ht⟩ := affinePoint_of_orient_zero hn (line_points_collinear P hpP hqP hwP)
    have htI := parameter_between_of_support U V L M hL hM hz hUV hp hq hw ht
    exact ⟨⟨t, htI⟩, coordinates_injective
      ((coordinates_pathPoint p q ⟨t, htI⟩).trans ht)⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨pathPoint_mem_piece_closure U V hz hUV hp hq t, pathPoint_mem_line P hpP hqP t⟩

theorem frontier_inter_seam (U V : BoundaryLift A b z)
    (L M P : GeodesicLine) (hL : L.carrier = U.axis) (hM : M.carrier = V.axis)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    {p q : ℍ} (hp : p ∈ U.axis) (hq : q ∈ V.axis) (hpP : p ∈ P.carrier) (hqP : q ∈ P.carrier) :
    frontier (piece X.val (D.side b) z) ∩ P.carrier = {p, q} := by
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨hw, hwP⟩
    have hm : w ∈ closure (piece X.val (D.side b) z) ∩ P.carrier := ⟨hw.1, hwP⟩
    obtain ⟨t, rfl⟩ := show w ∈ range (pathPoint p q) from
      (closed_piece_inter_seam U V L M P hL hM hz hUV hp hq hpP hqP) ▸ hm
    by_cases ht₀ : t.val = 0
    · have he : t = 0 := Subtype.ext ht₀
      have hpath : pathPoint p q t = p := he.symm ▸ pathPoint_start p q
      exact hpath.symm ▸ mem_insert p {q}
    by_cases ht₁ : t.val = 1
    · have he : t = 1 := Subtype.ext ht₁
      have hpath : pathPoint p q t = q := he.symm ▸ pathPoint_end p q
      exact hpath.symm ▸ mem_insert_of_mem p (mem_singleton q)
    have hi := open_segment_of_distinct_axes U V hz hUV hp hq t
      (lt_of_le_of_ne t.property.1 (Ne.symm ht₀)) (lt_of_le_of_ne t.property.2 ht₁)
    exact False.elim (hw.2 ((piece_open (D.openSide b)).interior_eq.symm ▸ hi))
  · intro w hw
    rcases mem_insert_iff.mp hw with rfl | hs
    · exact ⟨U.incident hp, hpP⟩
    · rw [mem_singleton_iff.mp hs]
      exact ⟨V.incident hq, hqP⟩

end Bolza.PaperSkeleton.MetricPants.IncidentSeamChords

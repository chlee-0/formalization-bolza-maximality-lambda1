/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSupports

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LiftedAffineSegments

open Set Topology Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open HyperbolicPolygons.FanCoordinates
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.LiftedPieceConvex MetricPants.LiftedSupports MetricPants.SupportingChordCrossing
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartBisectorGeodesics
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem off_line (L : GeodesicLine) : ∃ x : ℍ, x ∉ L.carrier := by
  rcases carrier_vertical_or_circle L with ⟨a, ha⟩ | ⟨a, R, hR, ha⟩
  · let x := verticalLine (a + 1) 0
    have hx : x ∈ range (verticalLine (a + 1)) := mem_range_self 0
    rw [verticalLine_range] at hx
    refine ⟨x, ?_⟩
    rw [ha]
    change x.re = a + 1 at hx
    change x.re ≠ a
    linarith
  · let x : ℍ := ⟨⟨a, R + 1⟩, by positivity⟩
    refine ⟨x, ?_⟩
    rw [ha]
    change ¬ (a - a) ^ 2 + (R + 1) ^ 2 = R ^ 2
    intro h
    nlinarith only [h, hR]

private theorem line_orient_zero (P : GeodesicLine) {p q w : ℍ}
    (hp : p ∈ P.carrier) (hq : q ∈ P.carrier) (hw : w ∈ P.carrier) :
    orient (coordinates p) (coordinates q) (coordinates w) = 0 := by
  obtain ⟨x, hx⟩ := off_line P
  have hnx : affineScore P (coordinates x) ≠ 0 := fun h => hx ((carrier_iff_equation P x).mpr h)
  have he := det_mul_score P hp hq w x
  rw [score_eq_zero P hw, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hnx

theorem interior_point_in_open_chord (U V : BoundaryLift A b z) (L M P : GeodesicLine)
    (hL : L.carrier = U.axis) (hM : M.carrier = V.axis)
    (hz : X.val.projection z ∈ D.side b) (hUV : U.axis ≠ V.axis)
    {p q w : ℍ} (hp : p ∈ U.axis) (hq : q ∈ V.axis)
    (hPp : p ∈ P.carrier) (hPq : q ∈ P.carrier) (hPw : w ∈ P.carrier)
    (hw : w ∈ piece X.val (D.side b) z) : coordinates w ∈ openSegment ℝ (coordinates p) (coordinates q) := by
  have hn : coordinates p ≠ coordinates q := by
    intro he
    have h := coordinates_injective he
    exact hUV (axes_eq_of_common_point U V hp (h.symm ▸ hq))
  obtain ⟨t, ht⟩ := affinePoint_of_orient_zero hn (line_orient_zero P hPp hPq hPw)
  have hp₀ : orientedScore z L (coordinates p) = 0 :=
    orientedScore_zero z L (hL.symm ▸ hp)
  have hq₀ : orientedScore z M (coordinates q) = 0 :=
    orientedScore_zero z M (hM.symm ▸ hq)
  have h₀ := orientedScore_affine z L (coordinates p) (coordinates q) t
  have h₁ := orientedScore_affine z M (coordinates p) (coordinates q) t
  rw [ht, hp₀, mul_zero, zero_add] at h₀
  rw [ht, hq₀, mul_zero, add_zero] at h₁
  have hpos₀ : 0 < t * orientedScore z L (coordinates q) :=
    h₀ ▸ orientedScore_pos U L hL hz hw
  have hpos₁ : 0 < (1 - t) * orientedScore z M (coordinates p) :=
    h₁ ▸ orientedScore_pos V M hM hz hw
  have ht₀ := pos_of_mul_pos_left hpos₀ (orientedScore_pos_on_other_axis U V L hL hz hUV hq).le
  have ht₁ := pos_of_mul_pos_left hpos₁
    (orientedScore_pos_on_other_axis V U M hM hz (Ne.symm hUV) hp).le
  rw [openSegment_eq_image]
  exact ⟨t, ⟨ht₀, sub_pos.mp ht₁⟩, ht⟩

def complexCoordinates (u : ℍ) : ℂ := Complex.equivRealProdCLM.symm (coordinates u)

theorem complexCoordinates_continuous : Continuous complexCoordinates :=
  Complex.equivRealProdCLM.symm.continuous.comp coordinates_continuous

theorem complexCoordinates_injective : Function.Injective complexCoordinates :=
  Complex.equivRealProdCLM.symm.injective.comp coordinates_injective

theorem complexCoordinates_openMap : IsOpenMap complexCoordinates :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap.comp coordinates_openMap

theorem complexCoordinates_frontier {C : Set ℍ} (ho : IsOpen C) {u : ℍ} (hu : u ∈ frontier C) :
    complexCoordinates u ∈ frontier (complexCoordinates '' C) := by
  refine ⟨image_closure_subset_closure_image complexCoordinates_continuous
    (mem_image_of_mem _ hu.1), ?_⟩
  rw [(complexCoordinates_openMap _ ho).interior_eq]
  rintro ⟨v, hv, he⟩
  exact hu.2 (ho.interior_eq.symm ▸ (complexCoordinates_injective he ▸ hv))

theorem complexCoordinates_convex (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) : Convex ℝ (complexCoordinates '' piece X.val (D.side b) z) := by
  let C := piece X.val (D.side b) z
  have hc : Convex ℝ (coordinates '' C) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b' ha hb hab
    have hb' : b' ≤ 1 := by linarith
    let t : unitInterval := ⟨b', hb, hb'⟩
    refine ⟨pathPoint p q t, pathPoint_mem_piece A b z hz hp hq t, ?_⟩
    rw [coordinates_pathPoint]
    change (1 - b') • coordinates p + b' • coordinates q = _
    rw [show 1 - b' = a by linarith]
  have hi : complexCoordinates '' C = Complex.equivRealProdCLM.symm '' (coordinates '' C) := by
    unfold complexCoordinates
    exact (image_image (⇑Complex.equivRealProdCLM.symm) coordinates C).symm
  change Convex ℝ (complexCoordinates '' C)
  rw [hi]
  exact hc.linear_image Complex.equivRealProdCLM.symm.toContinuousLinearMap.toLinearMap

theorem complexCoordinates_open_segment {p q w : ℍ}
    (hw : coordinates w ∈ openSegment ℝ (coordinates p) (coordinates q)) :
    complexCoordinates w ∈ openSegment ℝ (complexCoordinates p) (complexCoordinates q) := by
  rw [openSegment_eq_image] at hw ⊢
  obtain ⟨t, ht, he⟩ := hw
  refine ⟨t, ht, ?_⟩
  change (1 - t) • coordinates p + t • coordinates q = coordinates w at he
  change (1 - t) • Complex.equivRealProdCLM.symm (coordinates p) +
    t • Complex.equivRealProdCLM.symm (coordinates q) = Complex.equivRealProdCLM.symm (coordinates w)
  simpa only [map_add, map_smul] using congrArg (⇑Complex.equivRealProdCLM.symm) he

end Bolza.PaperSkeleton.MetricPants.LiftedAffineSegments

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSides
public import Bolza.PeakTraceLemmasWallFamily
public import Bolza.PeakTraceLemmasWallContact
public import Bolza.ThinPartFanTriangles
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SeparatorSideConvex

open Set Topology
open scoped UpperHalfPlane
open Bolza.ThinPartNativeHalfspaces
open Bolza.ThinPartCellRadial (coordinateHomeomorph)
open Bolza.ThinPartFanMeasure (spoke)
open Bolza.ThinPartFanTriangles (spoke_mem_iff)
open Bolza.PeakTraceLemmasWallFamily Bolza.PeakTraceLemmasWallContact
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.MetricPants.LiftedSides (piece)

private theorem chord_avoids_walls {T : Set ℍ} (W : WallFamily T) {z p q : ℍ}
    (hp : p ∈ connectedComponentIn Tᶜ z) (hq : q ∈ connectedComponentIn Tᶜ z)
    (t : unitInterval) : pathPoint p q t ∈ Tᶜ := by
  intro ht
  obtain ⟨i, hi⟩ := (W.mem_iff _).mp ht
  let L := W.line i
  have hn (v : ℍ) (hv : v ∈ connectedComponentIn Tᶜ z) : score L v ≠ 0 :=
    fun he => connectedComponentIn_subset Tᶜ z hv
      ((W.mem_iff v).mpr ⟨i, (score_zero_iff L v).mp he⟩)
  have hz := (score_zero_iff L _).mpr hi
  rw [score_pathPoint] at hz
  rcases isPreconnected_connectedComponentIn.mapsTo_Ioi_or_Iio
    (score_continuous L).continuousOn hn with hpos | hneg
  · have hlo := min_le_left (score L p) (score L q)
    have hhi := min_le_right (score L p) (score L q)
    have hm := lt_min (hpos hp) (hpos hq)
    have h₁ := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr t.property.2)
    have h₂ := mul_le_mul_of_nonneg_left hhi t.property.1
    nlinarith only [h₁, h₂, hm, hz]
  · have hlo := le_max_left (score L p) (score L q)
    have hhi := le_max_right (score L p) (score L q)
    have hm := max_lt (hneg hp) (hneg hq)
    have h₁ := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr t.property.2)
    have h₂ := mul_le_mul_of_nonneg_left hhi t.property.1
    nlinarith only [h₁, h₂, hm, hz]

private theorem affine_component_convex {T : Set ℍ} (W : WallFamily T) (z : ℍ) :
    Convex ℝ (coordinates '' connectedComponentIn Tᶜ z) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  let t : unitInterval := ⟨b, hb, by linarith⟩
  have hm : pathPoint p q t ∈ connectedComponentIn Tᶜ p := by
    apply (isPreconnected_range (pathPoint_continuous p q)).subset_connectedComponentIn
      ⟨0, pathPoint_start _ _⟩
    · rintro _ ⟨u, rfl⟩
      exact chord_avoids_walls W hp hq u
    · exact mem_range_self t
  refine ⟨pathPoint p q t, (connectedComponentIn_eq hp).symm ▸ hm, ?_⟩
  rw [coordinates_pathPoint]
  change (1 - b) • coordinates p + b • coordinates q = _
  rw [show 1 - b = a by linarith]

/-- The actual closed lift of the separator complement is geodesically
convex. All lifted walls are the native complete geodesic lines. -/
theorem closed_separator_piece_spoke {X : Surface} (η : SimpleGeodesic X)
    (z : ℍ) {p q : ℍ}
    (hp : p ∈ closure (piece X (range η.path)ᶜ z))
    (hq : q ∈ closure (piece X (range η.path)ᶜ z)) :
    spoke p q ⊆ closure (piece X (range η.path)ᶜ z) := by
  let C := piece X (range η.path)ᶜ z
  obtain ⟨W, _⟩ := cuff_walls η
  have hc : Convex ℝ (coordinates '' C) := affine_component_convex W z
  have hemb : IsEmbedding coordinates := IsEmbedding.subtypeVal.comp coordinateHomeomorph.isEmbedding
  have hp' := image_closure_subset_closure_image coordinates_continuous (mem_image_of_mem _ hp)
  have hq' := image_closure_subset_closure_image coordinates_continuous (mem_image_of_mem _ hq)
  intro w hw
  change w ∈ closure C
  rw [hemb.closure_eq_preimage_closure_image]
  exact hc.closure.segment_subset hp' hq' ((spoke_mem_iff _ _ _).mp hw)

end Bolza.PeakTriple.SeparatorSideConvex

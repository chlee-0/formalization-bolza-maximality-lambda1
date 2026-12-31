/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.IncidentSeamChords
public import Bolza.ThetaFamily.DoubleAtlasGeometry
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CyclicChamberHexagon

open Set Topology
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area
open ThinPartNativeHalfspaces
open MetricPants.IncidentSeamChords
open ThetaFamily.DoubleAtlasGeometry (score_continuous)
open scoped UpperHalfPlane

/-- A cyclic six-edge frontier in the actual cover. The supporting lines
have arbitrary coorientations. The incidence fields are the geometric
information required of a cut-chamber boundary walk. -/
structure SixEdgeBoundary (Ω : Set ℍ) where
  vertex : Fin 6 → ℍ
  line : Fin 6 → GeodesicLine
  start_mem : ∀ i, vertex i ∈ (line i).carrier
  end_mem : ∀ i, vertex (i + 1) ∈ (line i).carrier
  perpendicular : ∀ i, (line i).Perpendicular (line (i + 1))
  avoids : ∀ i {w}, w ∈ Ω → w ∉ (line i).carrier
  other_off : ∀ i j, j ≠ i → j ≠ i + 1 → vertex j ∉ (line i).carrier
  frontier_eq : frontier Ω = ⋃ i, range (pathPoint (vertex i) (vertex (i + 1)))

private def flip (L : GeodesicLine) : GeodesicLine :=
  ⟨-L.outward, by simp only [form_neg_left, form_neg_right, neg_neg, L.unit]⟩

private def faceAway (z : ℍ) (L : GeodesicLine) : GeodesicLine :=
  if form (coord z) L.outward < 0 then L else flip L

private theorem faceAway_carrier (z : ℍ) (L : GeodesicLine) :
    (faceAway z L).carrier = L.carrier := by
  unfold faceAway
  split
  · rfl
  · ext w
    change form (coord w) (-L.outward) = 0 ↔ form (coord w) L.outward = 0
    rw [form_neg_right, neg_eq_zero]

private theorem faceAway_perpendicular (z : ℍ) {L M : GeodesicLine} (h : L.Perpendicular M) :
    (faceAway z L).Perpendicular (faceAway z M) := by
  unfold faceAway
  split <;> split <;> simpa [flip, GeodesicLine.Perpendicular] using h

private theorem faceAway_negative {Ω : Set ℍ} (hc : IsPreconnected Ω) {z w : ℍ}
    (hz : z ∈ Ω) (hw : w ∈ Ω) (L : GeodesicLine) (hne : ∀ x ∈ Ω, x ∉ L.carrier) :
    form (coord w) (faceAway z L).outward < 0 := by
  have hn (x : ℍ) (hx : x ∈ Ω) : form (coord x) L.outward ≠ 0 := hne x hx
  rcases hc.mapsTo_Ioi_or_Iio (score_continuous L).continuousOn hn with h | h
  · have hz' : 0 < form (coord z) L.outward := h hz
    have hw' : 0 < form (coord w) L.outward := h hw
    simp only [faceAway, if_neg (not_lt_of_ge hz'.le), flip, form_neg_right]
    exact neg_lt_zero.mpr hw'
  · have hz' : form (coord z) L.outward < 0 := h hz
    have hw' : form (coord w) L.outward < 0 := mem_Iio.mp (h hw)
    simpa only [faceAway, if_pos hz'] using hw'

private theorem faceAway_nonpos_of_closure {Ω : Set ℍ} (hc : IsPreconnected Ω) {z w : ℍ}
    (hz : z ∈ Ω) (hw : w ∈ closure Ω) (L : GeodesicLine) (hne : ∀ x ∈ Ω, x ∉ L.carrier) :
    form (coord w) (faceAway z L).outward ≤ 0 := by
  have hclosed : IsClosed (faceAway z L).halfPlane :=
    isClosed_le (score_continuous (faceAway z L)) continuous_const
  exact closure_minimal (fun _ hx => (faceAway_negative hc hz hx L hne).le) hclosed hw

private theorem vertex_mem_closure {Ω : Set ℍ} (B : SixEdgeBoundary Ω) (i : Fin 6) :
    B.vertex i ∈ closure Ω := by
  apply frontier_subset_closure
  rw [B.frontier_eq]
  have hp : pathPoint (B.vertex i) (B.vertex (i + 1)) 0 = B.vertex i := pathPoint_start _ _
  exact mem_iUnion.mpr ⟨i, 0, hp⟩

private def hexagon (Ω : Set ℍ) (B : SixEdgeBoundary Ω) (hc : IsPreconnected Ω) (z : ℍ)
    (hz : z ∈ Ω) : RightAngledHexagon where
  vertex := B.vertex
  line i := faceAway z (B.line i)
  start_mem i := (faceAway_carrier z (B.line i)).symm ▸ B.start_mem i
  end_mem i := (faceAway_carrier z (B.line i)).symm ▸ B.end_mem i
  right_angle i := faceAway_perpendicular z (B.perpendicular i)
  strict_side i j hij hij' := by
    have hle := faceAway_nonpos_of_closure hc hz (vertex_mem_closure B j) (B.line i)
      (fun _ hw => B.avoids i hw)
    refine lt_of_le_of_ne hle ?_
    intro he
    have hw : B.vertex j ∈ (faceAway z (B.line i)).carrier := he
    exact B.other_off i j hij hij' ((faceAway_carrier z (B.line i)) ▸ hw)

private theorem frontier_on_wall {Ω : Set ℍ} (B : SixEdgeBoundary Ω) {w : ℍ} (hw : w ∈ frontier Ω) :
    ∃ i, w ∈ (B.line i).carrier := by
  rw [B.frontier_eq] at hw
  obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hw
  exact ⟨i, pathPoint_mem_line (B.line i) (B.start_mem i) (B.end_mem i) t⟩

private theorem pathPoint_negative (L : GeodesicLine) {p q : ℍ}
    (hp : form (coord p) L.outward < 0) (hq : form (coord q) L.outward ≤ 0)
    (t : unitInterval) (ht : t.val < 1) : form (coord (pathPoint p q t)) L.outward < 0 := by
  have hp' : affineScore L (coordinates p) < 0 := by
    rw [score_eq]
    exact mul_neg_of_neg_of_pos hp (mul_pos two_pos p.im_pos)
  have hq' : affineScore L (coordinates q) ≤ 0 := by
    rw [score_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hq (mul_nonneg two_pos.le q.im_pos.le)
  have he : affineScore L (coordinates (pathPoint p q t)) < 0 := by
    rw [coordinates_pathPoint, score_affine_two]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht) hp')
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 hq')
  rw [score_eq] at he
  exact neg_of_mul_neg_left he (mul_nonneg two_pos.le (pathPoint p q t).im_pos.le)

private theorem strict_points_mem {Ω : Set ℍ} (hΩ : IsOpen Ω) (B : SixEdgeBoundary Ω)
    (hc : IsPreconnected Ω) {z w : ℍ} (hz : z ∈ Ω)
    (hw : ∀ i, form (coord w) (faceAway z (B.line i)).outward < 0) : w ∈ Ω := by
  let p := pathPoint z w
  have h₀ : p 0 = z := pathPoint_start _ _
  have h₁ : p 1 = w := pathPoint_end _ _
  have hp : range p ⊆ (frontier Ω)ᶜ := by
    rintro _ ⟨t, rfl⟩ ht
    obtain ⟨i, hi⟩ := frontier_on_wall B ht
    have hi' : p t ∈ (faceAway z (B.line i)).carrier := (faceAway_carrier z (B.line i)).symm ▸ hi
    have hne : form (coord (p t)) (faceAway z (B.line i)).outward < 0 := by
      rcases t.property.2.lt_or_eq with ht' | ht'
      · exact pathPoint_negative _ (faceAway_negative hc hz hz (B.line i) (fun _ h => B.avoids i h))
          (hw i).le t ht'
      · have he : t = 1 := Subtype.ext ht'
        have hpw : p t = w := (congrArg p he).trans h₁
        rw [hpw]
        exact hw i
    exact hne.ne hi'
  rw [compl_frontier_eq_union_interior, interior_compl, hΩ.interior_eq] at hp
  have hpre : IsPreconnected (range p) := isPreconnected_range (pathPoint_continuous z w)
  have hd : Disjoint Ω (closure Ω)ᶜ := disjoint_left.mpr fun _ he hn => hn (subset_closure he)
  exact hpre.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl hd hp
    ⟨z, ⟨0, h₀⟩, hz⟩ ⟨1, h₁⟩

/-- The cyclic frontier of a lifted cut chamber determines its actual
right-angled hexagon. Its closed half-plane intersection is exactly
the closure of the chamber. -/
theorem hexagon_of_six_edge_boundary (Ω : Set ℍ) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (B : SixEdgeBoundary Ω) :
    ∃ H : RightAngledHexagon, H.vertex = B.vertex ∧
      (∀ i, (H.line i).carrier = (B.line i).carrier) ∧ region H = closure Ω := by
  obtain ⟨z, hz⟩ := hc.nonempty
  let H := hexagon Ω B hc.isPreconnected z hz
  refine ⟨H, rfl, fun i => faceAway_carrier z (B.line i), Subset.antisymm ?_ ?_⟩
  · intro w hw
    let p := pathPoint z w
    have h₁ : p 1 = w := pathPoint_end _ _
    have hsub : p '' Ico (0 : unitInterval) 1 ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩
      apply strict_points_mem hΩ B hc.isPreconnected hz
      intro i
      exact pathPoint_negative _ (faceAway_negative hc.isPreconnected hz hz (B.line i)
        (fun _ h => B.avoids i h)) (mem_iInter.mp hw i) t ht.2
    have hlimit : (1 : unitInterval) ∈ closure (Ico (0 : unitInterval) 1) := by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have him := image_closure_subset_closure_image (pathPoint_continuous z w)
      (mem_image_of_mem p hlimit)
    rw [h₁] at him
    exact closure_mono hsub him
  · intro w hw
    exact mem_iInter.mpr fun i => faceAway_nonpos_of_closure hc.isPreconnected hz hw
      (B.line i) (fun _ hx => B.avoids i hx)

end Bolza.PaperSkeleton.MetricPants.CyclicChamberHexagon

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ConvexCrosscuts
public import Bolza.PaperSkeleton.MetricPants.LiftedAffineSegments

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.IncidentCrosscuts

open Set Topology Model Theta MetricPants.ActualCollars MetricPants.BoundaryOrbits
open MetricPants.LiftedSides MetricPants.LorentzCuffLine MetricPants.LiftedPieceConvex
open MetricPants.LiftedSupports MetricPants.LiftedAffineSegments
open MetricPants.SupportingChordCrossing MetricPants.ConvexCrosscuts
open ThinPartNativeHalfspaces HyperbolicPolygons.Lines
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

/-- With four distinct incident axes, a crossing of the straight chords
forces an intersection of the given proper lifted arcs. -/
theorem incident_crosscuts_intersect (W : Fin 4 → BoundaryLift A b z)
    (hW : Pairwise fun i j => (W i).axis ≠ (W j).axis)
    (hz : X.val.projection z ∈ D.side b)
    (p : Fin 4 → ℍ) (hp : ∀ i, p i ∈ (W i).axis)
    (hcross : (openSegment ℝ (coordinates (p 0)) (coordinates (p 1)) ∩
      openSegment ℝ (coordinates (p 2)) (coordinates (p 3))).Nonempty)
    (α β : C(unitInterval, ℍ)) (hαi : Function.Injective α) (hβi : Function.Injective β)
    (hα₀ : α 0 ∈ (W 0).axis) (hα₁ : α 1 ∈ (W 1).axis)
    (hβ₀ : β 0 ∈ (W 2).axis) (hβ₁ : β 1 ∈ (W 3).axis)
    (hα : ∀ t ∈ Ioo (0 : unitInterval) 1, α t ∈ piece X.val (D.side b) z)
    (hβ : ∀ t ∈ Ioo (0 : unitInterval) 1, β t ∈ piece X.val (D.side b) z) :
    (range α ∩ range β).Nonempty := by
  classical
  let C := piece X.val (D.side b) z
  let q : Fin 4 → ℍ := ![α 0, α 1, β 0, β 1]
  have hq (i : Fin 4) : q i ∈ (W i).axis := by
    fin_cases i
    · exact hα₀
    · exact hα₁
    · exact hβ₀
    · exact hβ₁
  choose L hL using fun i => incident_axis_lorentz_line (W i)
  have hdiag (i : Fin 4) : orientedScore z (L i) (coordinates (p i)) = 0 ∧
      orientedScore z (L i) (coordinates (q i)) = 0 :=
    ⟨orientedScore_zero z (L i) ((hL i).symm ▸ hp i),
      orientedScore_zero z (L i) ((hL i).symm ▸ hq i)⟩
  have hpos (i j : Fin 4) (hij : i ≠ j) :
      0 < orientedScore z (L i) (coordinates (p j)) ∧
      0 < orientedScore z (L i) (coordinates (q j)) :=
    ⟨orientedScore_pos_on_other_axis (W i) (W j) (L i) (hL i) hz (hW hij) (hp j),
      orientedScore_pos_on_other_axis (W i) (W j) (L i) (hL i) hz (hW hij) (hq j)⟩
  obtain ⟨v, hv₀, hv₁⟩ := crossing_of_sliding_endpoints (fun i => orientedScore z (L i))
    (fun i => orientedScore_affine z (L i)) (coordinates ∘ p) (coordinates ∘ q) hdiag hpos hcross
  have hex : ∃ w ∈ C, coordinates w = v := by
    rw [openSegment_eq_image] at hv₀
    obtain ⟨r, hr, he⟩ := hv₀
    let t : unitInterval := ⟨r, hr.1.le, hr.2.le⟩
    refine ⟨pathPoint (q 0) (q 1) t,
      open_segment_of_distinct_axes (W 0) (W 1) hz (hW (by decide +kernel : (0 : Fin 4) ≠ 1))
        (hq 0) (hq 1) t hr.1 hr.2, ?_⟩
    exact (coordinates_pathPoint _ _ t).trans he
  obtain ⟨w, hw, he⟩ := hex
  have hwα : coordinates w ∈ openSegment ℝ (coordinates (α 0)) (coordinates (α 1)) := he.symm ▸ hv₀
  have hwβ : coordinates w ∈ openSegment ℝ (coordinates (β 0)) (coordinates (β 1)) := he.symm ▸ hv₁
  let F : C(unitInterval, ℂ) := ⟨fun t => complexCoordinates (α t), complexCoordinates_continuous.comp α.continuous⟩
  let G : C(unitInterval, ℂ) := ⟨fun t => complexCoordinates (β t), complexCoordinates_continuous.comp β.continuous⟩
  have ho : IsOpen C := piece_open (D.openSide b)
  have hne (i : Fin 4) (hi : (3 : Fin 4) ≠ i) : complexCoordinates (q 3) ≠ complexCoordinates (q i) := by
    intro h
    exact hW hi (axes_eq_of_common_point (W 3) (W i) (hq 3)
      ((complexCoordinates_injective h).symm ▸ hq i))
  obtain ⟨v', ⟨s, hs⟩, ⟨t, ht⟩⟩ := convex_crosscuts_intersect
    (complexCoordinates_openMap _ ho) (complexCoordinates_convex A b z hz) F G
    (complexCoordinates_injective.comp hαi) (complexCoordinates_injective.comp hβi)
    (fun t ht => mem_image_of_mem _ (hα t ht)) (fun t ht => mem_image_of_mem _ (hβ t ht))
    (complexCoordinates_frontier ho ((W 0).incident hα₀))
    (complexCoordinates_frontier ho ((W 1).incident hα₁))
    (complexCoordinates_frontier ho ((W 2).incident hβ₀))
    (complexCoordinates_frontier ho ((W 3).incident hβ₁))
    (hne 1 (by decide +kernel)) (hne 0 (by decide +kernel)) (complexCoordinates w) (mem_image_of_mem _ hw)
    (complexCoordinates_open_segment hwα) (complexCoordinates_open_segment hwβ)
  exact ⟨α s, mem_range_self s, ⟨t, complexCoordinates_injective (ht.trans hs.symm)⟩⟩

end Bolza.PaperSkeleton.MetricPants.IncidentCrosscuts

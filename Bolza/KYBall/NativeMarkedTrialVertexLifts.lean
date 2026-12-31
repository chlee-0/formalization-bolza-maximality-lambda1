/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MarkedTrialVertexIsolation
import Bolza.KYBall.NativeMarkedTrialLocalWallCover

/-! Transfer isolated tile vertices from marked Klein coordinates to the native lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialVertexLifts

open Filter Set Topology
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open NativeMarkedTrialTessellation (TileIndex)
open NativeMarkedTrialKleinCover (kleinTile)
open NativeKleinPatch (coordinates_continuous coordinates_mem_disk upperPoint_coordinates)
open NativeKleinMetric (upperPoint)
open KleinOctagonMirrors (coordinates)

private theorem coordinates_injective : Function.Injective coordinates :=
  fun _ _ h => by
    have he := congrArg upperPoint h
    rwa [upperPoint_coordinates, upperPoint_coordinates] at he

/-- In the Bolza universal cover every lift has a punctured open ball
avoiding all marked tile vertices. The radius is below the native
embedded-disk bound. -/
theorem isolated_vertex_lifts (I : ℍ ≃ᵢ ℍ)
    (vertices : TileIndex → Set Plane)
    (hfinite : ∀ i, (vertices i).Finite)
    (hsub : ∀ i, vertices i ⊆ kleinTile i) (z : ℍ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ w ∈ Metric.ball z r \ {z}, ∀ i, coordinates (I.symm w) ∉ vertices i := by
  let p := coordinates (I.symm z)
  obtain ⟨s, hs, _, hvertices⟩ :=
    MarkedTrialVertexIsolation.exists_ball_avoiding_other_vertices vertices hfinite hsub
      (coordinates_mem_disk (I.symm z))
  have hcont : Continuous (coordinates ∘ I.symm) :=
    coordinates_continuous.comp I.symm.continuous
  have hz : z ∈ (coordinates ∘ I.symm) ⁻¹' Metric.ball p s := by
    change p ∈ Metric.ball p s
    exact Metric.mem_ball_self hs
  have hnhds : (coordinates ∘ I.symm) ⁻¹' Metric.ball p s ∈ 𝓝 z :=
    (Metric.isOpen_ball.preimage hcont).mem_nhds hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro w hw
  have hin : coordinates (I.symm w) ∈ Metric.ball p s :=
    hball (Metric.ball_subset_ball (min_le_left _ _) hw.1)
  exact hvertices _ hin (fun he => hw.2 (I.symm.injective (coordinates_injective he)))

/-- Lifts whose marked Klein coordinate is a vertex of an incident tile. -/
def vertexLifts (I : ℍ ≃ᵢ ℍ) : Set ℍ :=
  {z | ∃ i, coordinates (I.symm z) ∈ NativeMarkedTrialLocalWallCover.kleinVertices i}

theorem punctured_ball_subset_compl_vertexLifts (I : ℍ ≃ᵢ ℍ) (z : ℍ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Metric.ball z r \ {z} ⊆ (vertexLifts I)ᶜ := by
  have hfinite (i : TileIndex) : (NativeMarkedTrialLocalWallCover.kleinVertices i).Finite := by
    have hRef : NativeMarkedTrialLocalWallCover.referenceVertices.Finite := by
      unfold NativeMarkedTrialLocalWallCover.referenceVertices
      exact ((finite_singleton _).insert _).insert _
    exact ((hRef.image upperPoint).image (NativeMarkedTrialTessellation.tileIsometry i)).image coordinates
  obtain ⟨r, hr, hr₁, havoid⟩ := isolated_vertex_lifts I _
    hfinite NativeMarkedTrialLocalWallCover.kleinVertices_subset z
  refine ⟨r, hr, hr₁, ?_⟩
  intro w hw hwbad
  obtain ⟨i, hi⟩ := hwbad
  exact havoid w hw i hi

end Bolza.KYBall.NativeMarkedTrialVertexLifts

#print axioms Bolza.KYBall.NativeMarkedTrialVertexLifts.isolated_vertex_lifts

#print axioms Bolza.KYBall.NativeMarkedTrialVertexLifts.punctured_ball_subset_compl_vertexLifts

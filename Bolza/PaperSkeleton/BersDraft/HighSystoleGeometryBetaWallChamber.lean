/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.NativeSeamChambers
public import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallChamber

open Set Model Geodesics ClosedGeodesicsLoops
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoordinates
open MetricPants.LiftedSupports MetricPants.NativeSeamChambers
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

/-- Equal strict signs for every lifted wall put two lifts in the same
component upstairs. The component projects inside the cuff complement. -/
theorem projected_chamber_of_same_scores {X : Surface} (β : SimpleGeodesic X)
    {ι : Type} (L : ι → GeodesicLine)
    (hwall : (⋃ i, (L i).carrier) = X.projection ⁻¹' range β.path)
    {u v : ℍ} (huv : ∀ i, 0 < affineScore (L i) (coordinates u) *
      affineScore (L i) (coordinates v)) :
    ∃ T : Set X.carrier, IsPreconnected T ∧
      X.projection u ∈ T ∧ X.projection v ∈ T ∧ T ⊆ (range β.path)ᶜ := by
  let E := removedLines (univ : Set ℍ) L
  have hu : u ∈ E := by
    refine ⟨mem_univ _, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hp := huv i
    rw [score_eq_zero (L i) hi, zero_mul] at hp
    exact (lt_irrefl _ hp)
  have he : connectedComponentIn E u = sameSides (univ : Set ℍ) L u :=
    component_eq_sameSides _ _ (fun _ _ _ => mem_univ _) hu
  have hv : v ∈ connectedComponentIn E u := by
    rw [he]
    exact ⟨mem_univ _, huv⟩
  refine ⟨X.projection '' connectedComponentIn E u,
    isPreconnected_connectedComponentIn.image _ (projection_continuous X).continuousOn,
    ⟨u, mem_connectedComponentIn hu, rfl⟩, ⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzβ
  have hz' := (connectedComponentIn_subset E u hz).2
  apply hz'
  rw [hwall]
  exact hzβ

/-- Lifting a path in the cuff complement preserves its strict signs at
all lifted walls. -/
theorem same_scores_of_lifted_component {X : Surface} (β : SimpleGeodesic X)
    {ι : Type} (L : ι → GeodesicLine)
    (hwall : (⋃ i, (L i).carrier) = X.projection ⁻¹' range β.path)
    {u v : ℍ} (hu : X.projection u ∉ range β.path)
    (hv : v ∈ connectedComponentIn (X.projection ⁻¹' (range β.path)ᶜ) u) :
    ∀ i, 0 < affineScore (L i) (coordinates v) * affineScore (L i) (coordinates u) := by
  have he : removedLines (univ : Set ℍ) L = X.projection ⁻¹' (range β.path)ᶜ := by
    ext w
    simp [removedLines, hwall]
  have hu' : u ∈ removedLines (univ : Set ℍ) L := by
    rw [he]
    exact hu
  rw [← he, component_eq_sameSides _ _ (fun _ _ _ => mem_univ _) hu'] at hv
  intro i
  simpa only [orientedScore, mul_comm] using hv.2 i

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallChamber

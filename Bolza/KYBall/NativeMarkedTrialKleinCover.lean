/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialTessellation
import Bolza.KYBall.NativeKleinPatchAtlas

/-! The verified hyperbolic triangle cover in the marked Klein plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialKleinCover

open Filter Set Topology
open scoped ContDiff UpperHalfPlane
open ThinPartFermi (Plane)
open NativeKleinPatch (disk disk_open upperChart upperPoint_coordinates coordinates_continuous)
open NativeKleinMetric (upperPoint coordinates_upperPoint)
open NativeMarkedTrialTessellation (TileIndex tile tileIsometry tiles_cover tiles_locallyFinite)
open OctagonTriangleInteriors (reflectedRegion)
open KleinOctagonMirrors (coordinates)

def kleinTile (i : TileIndex) : Set Plane := coordinates '' tile i

theorem kleinTile_closed (i : TileIndex) : IsClosed (kleinTile i) :=
  ((OctagonReflectedClosure.closure_compact.image (tileIsometry i).continuous).image
    coordinates_continuous).isClosed

theorem kleinTiles_cover : disk ⊆ ⋃ i : TileIndex, kleinTile i := by
  intro p hp
  have hz : upperPoint p ∈ ⋃ i : TileIndex, tile i := by
    rw [tiles_cover]
    exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i, upperPoint p, hi, coordinates_upperPoint hp⟩

def kleinOpenTile (i : TileIndex) : Set Plane := coordinates '' (tileIsometry i '' reflectedRegion)

theorem kleinOpenTile_open (i : TileIndex) : IsOpen (kleinOpenTile i) :=
  upperChart.isOpen_image_of_subset_source
    ((tileIsometry i).toHomeomorph.isOpenMap _ OctagonReflectedClosure.reflectedRegion_open)
    (subset_univ _)

theorem closure_kleinOpenTile (i : TileIndex) : closure (kleinOpenTile i) = kleinTile i := by
  let J := (tileIsometry i).toHomeomorph
  have hC : IsCompact (closure (J '' reflectedRegion)) := by
    rw [← J.image_closure]
    exact OctagonReflectedClosure.closure_compact.image J.continuous
  change closure (coordinates '' (J '' reflectedRegion)) =
    coordinates '' (J '' closure reflectedRegion)
  rw [← image_closure_of_isCompact hC coordinates_continuous.continuousOn, ← J.image_closure]

/-- Every point of a closed tile is a limit of distinct points of that tile. -/
theorem kleinTile_limit {i : TileIndex} {p : Plane} (hp : p ∈ kleinTile i) :
    p ∈ closure (kleinTile i \ {p}) := by
  have hc : p ∈ closure (kleinOpenTile i) := (closure_kleinOpenTile i).symm ▸ hp
  have hsub : kleinOpenTile i ⊆ kleinTile i :=
    (closure_kleinOpenTile i) ▸ subset_closure
  apply mem_closure_iff_nhds.mpr
  intro O hO
  obtain ⟨W, hWO, hW, hpW⟩ := mem_nhds_iff.mp hO
  obtain ⟨q, hqW, hqT⟩ := mem_closure_iff_nhds.mp hc W (hW.mem_nhds hpW)
  by_cases hqp : q = p
  · subst q
    have ho := (hW.inter (kleinOpenTile_open i)).mem_nhds (show p ∈ W ∩ kleinOpenTile i from ⟨hpW, hqT⟩)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ho
    let z : Plane := (p.1 + r / 2, p.2)
    have hz : z ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      change max (dist (p.1 + r / 2) p.1) (dist p.2 p.2) < r
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr), dist_self]
      exact max_lt (by linarith) hr
    have hn : z ∉ ({p} : Set Plane) := by
      intro he
      have he' := congrArg Prod.fst (mem_singleton_iff.mp he)
      change p.1 + r / 2 = p.1 at he'
      linarith
    exact ⟨z, hWO (hball hz).1, hsub (hball hz).2, hn⟩
  · exact ⟨q, hWO hqW, hsub hqT, hqp⟩

/-- Only finitely many actual marked triangles meet a sufficiently small
planar neighborhood of each point inside the Klein disk. -/
theorem kleinTiles_finite_near {p : Plane} (hp : p ∈ disk) :
    ∃ S ∈ 𝓝 p, {i | (kleinTile i ∩ S).Nonempty}.Finite := by
  obtain ⟨T, hT, hfin⟩ := tiles_locallyFinite (upperPoint p)
  have hU : ContinuousAt upperPoint p :=
    (show ContinuousOn upperPoint disk from upperChart.continuousOn_symm).continuousAt
      (disk_open.mem_nhds hp)
  let S : Set Plane := upperPoint ⁻¹' T
  have hS : S ∈ 𝓝 p := hU hT
  refine ⟨S, hS, hfin.subset ?_⟩
  rintro i ⟨q, ⟨z, hz, rfl⟩, hq⟩
  have hq' : upperPoint (coordinates z) ∈ T := hq
  rw [upperPoint_coordinates] at hq'
  exact ⟨z, hz, hq'⟩

/-- All tile branch coordinate maps are smooth in the same marked plane. -/
theorem contDiffAt_tileReadout (i : TileIndex) {p : Plane} (hp : p ∈ disk) :
    ContDiffAt ℝ ω (coordinates ∘ (tileIsometry i).symm ∘ upperPoint) p :=
  NativeKleinPatchAtlas.contDiffAt_coordinateChange (tileIsometry i).symm hp

end Bolza.KYBall.NativeMarkedTrialKleinCover

#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.kleinTile_closed
#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.kleinTiles_cover
#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.kleinTiles_finite_near
#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.contDiffAt_tileReadout

#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.kleinOpenTile_open
#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.closure_kleinOpenTile
#print axioms Bolza.KYBall.NativeMarkedTrialKleinCover.kleinTile_limit

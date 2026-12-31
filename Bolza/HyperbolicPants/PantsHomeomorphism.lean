/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PlanarPantsDescent
import Bolza.HyperbolicPants.BoundaryDiskTransport
import Bolza.HyperbolicPants.HexagonBoundary
import Bolza.HyperbolicPants.RectangleBoundary

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PantsHomeomorphism
open Set HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open HyperbolicPants.HexagonDisk HyperbolicPants.PlanarHalfDisk
open HyperbolicPants.PlanarPants HyperbolicPants.BoundaryDiskTransport
open HyperbolicPants.PlanarPantsDescent
open ThinPartNativeHalfspaces (coordinates coordinates_injective)
open PaperSkeleton.Theta (pantsRegion)

private theorem labelled_boundary (H : RightAngledHexagon) :
    ∃ f : frontier (polygon H) ≃ₜ frontier rectangle,
      ∀ (i : Fin 3) (p : frontier (polygon H)),
        (f p).val ∈ axisSeam i ↔ p.val ∈ coordinates '' H.side (seamIndex i) := by
  obtain ⟨f, hf⟩ := BoundaryCycle.exists_match (HexagonBoundary.cycle H) RectangleBoundary.cycle
  refine ⟨f, fun i p => ?_⟩
  rw [RectangleBoundary.mem_cycle_edge, HexagonBoundary.mem_cycle_edge]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, f.injective ((hf _ t).trans ht)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, (hf _ t).symm⟩

private theorem polygon_closed (H : RightAngledHexagon) : IsClosed (polygon H) :=
  ((HyperbolicPants.Topology.region_compact H).image
    ThinPartNativeHalfspaces.coordinates_continuous).isClosed

private theorem side_image_subset_frontier (H : RightAngledHexagon) (i : Fin 6) :
    coordinates '' H.side i ⊆ frontier (polygon H) := by
  rw [polygon_frontier]
  exact subset_iUnion (fun j => coordinates '' H.side j) i

private theorem labelled_polygon (H : RightAngledHexagon) :
    ∃ e : polygon H ≃ₜ rectangle,
      ∀ (i : Fin 3) (p : polygon H),
        (e p).val ∈ axisSeam i ↔ p.val ∈ coordinates '' H.side (seamIndex i) := by
  obtain ⟨a, has, haf⟩ := polygon_disk H
  obtain ⟨b, hbt, hbf⟩ := rectangle_disk
  obtain ⟨f, hf⟩ := labelled_boundary H
  obtain ⟨e, he⟩ := extend_chart a b has hbt haf hbf f
  refine ⟨e, fun i p => ?_⟩
  constructor
  · intro hp
    let q : frontier rectangle := ⟨(e p).val, RectangleBoundary.axisSeam_subset_frontier i hp⟩
    let w : frontier (polygon H) := f.symm q
    have hw : w.val ∈ polygon H := by
      have h := frontier_subset_closure w.property
      rwa [(polygon_closed H).closure_eq] at h
    let z : polygon H := ⟨w.val, hw⟩
    have hz : (e z).val = (e p).val :=
      (he z w.property).trans (congrArg (fun x : frontier rectangle => x.val) (f.apply_symm_apply q))
    have hmem : (f w).val ∈ axisSeam i := by
      change (f (f.symm q)).val ∈ axisSeam i
      rw [f.apply_symm_apply]
      exact hp
    have hzp : z = p := e.injective (Subtype.ext hz)
    have hm : z.val ∈ coordinates '' H.side (seamIndex i) := (hf i w).mp hmem
    exact hzp ▸ hm
  · intro hp
    have hfront := side_image_subset_frontier H (seamIndex i) hp
    rw [he p hfront]
    exact (hf i ⟨p.val, hfront⟩).mpr hp

/-- Match the three labelled hexagon seams with the three intervals on
the bottom of the rectangle. -/
theorem labelled_rectangle (H : RightAngledHexagon) :
    ∃ e : Gluing.Piece H ≃ₜ PlanarHalfDisk.rectangle,
      ∀ (i : Fin 3) (p : Gluing.Piece H),
        (e p).val ∈ PlanarPants.axisSeam i ↔ p.val ∈ H.side (Gluing.seamIndex i) := by
  obtain ⟨e, he⟩ := labelled_polygon H
  refine ⟨(piecePolygon H).trans e, fun i p => ?_⟩
  change (e (piecePolygon H p)).val ∈ axisSeam i ↔ p.val ∈ H.side (seamIndex i)
  rw [he, HexagonBoundary.piecePolygon_val]
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzp : z = p.val := coordinates_injective heq
    exact hzp ▸ hz
  · intro hp
    exact ⟨p.val, hp, rfl⟩

/-- Buser's seam double of a closed right-angled hexagon is a pair of pants. -/
theorem pants_homeomorph (H : RightAngledHexagon) :
    Nonempty (Gluing.Pants H ≃ₜ PaperSkeleton.Theta.pantsRegion) := by
  obtain ⟨e, he⟩ := labelled_rectangle H
  exact ⟨from_labelled_rectangle H e he⟩

end Bolza.HyperbolicPants.PantsHomeomorphism

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Topology
public import Bolza.ThinPartNativeHalfspaces
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Connected.Basic
import all Bolza.HyperbolicPants.HexagonDisk
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakComparedSwitchesHexagonInterior

open Set Topology
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Piece)
open HyperbolicPants.HexagonDisk (polygon piecePolygon polygon_convex polygon_interior_nonempty)
open ThinPartNativeHalfspaces (coordinates coordinates_continuous coordinates_injective)
open ThinPartCellRadial (coordinates_openMap)
open scoped UpperHalfPlane

/-- The open interior in affine coordinates, pulled back to the native plane. -/
def hexagonInterior (H : RightAngledHexagon) : Set ℍ :=
  coordinates ⁻¹' interior (coordinates '' HyperbolicPolygons.Area.region H)

theorem hexagonInterior_open (H : RightAngledHexagon) : IsOpen (hexagonInterior H) :=
  isOpen_interior.preimage coordinates_continuous

theorem hexagonInterior_subset (H : RightAngledHexagon) :
    hexagonInterior H ⊆ HyperbolicPolygons.Area.region H := by
  intro p hp
  obtain ⟨q, hq, he⟩ := interior_subset (show coordinates p ∈ interior (polygon H) from hp)
  exact coordinates_injective he ▸ hq

private theorem coordinates_interior_image (H : RightAngledHexagon) :
    coordinates '' hexagonInterior H = interior (polygon H) := by
  change coordinates '' (coordinates ⁻¹' interior (polygon H)) = _
  apply image_preimage_eq_of_subset
  rintro _ h
  obtain ⟨q, _, rfl⟩ := interior_subset h
  exact mem_range_self q

theorem hexagonInterior_connected (H : RightAngledHexagon) :
    IsConnected (hexagonInterior H) := by
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap
    coordinates_continuous coordinates_injective coordinates_openMap
  refine ⟨?_, ?_⟩
  · have hn : (coordinates '' hexagonInterior H).Nonempty :=
      (coordinates_interior_image H).symm ▸ polygon_interior_nonempty H
    obtain ⟨_, p, hp, _⟩ := hn
    exact ⟨p, hp⟩
  · apply he.isEmbedding.isInducing.isPreconnected_image.mp
    rw [coordinates_interior_image]
    exact (polygon_convex H).interior.isPreconnected

/-- Equality of continuous readouts on the interior extends to the full labelled hexagon. -/
theorem eq_on_closed_hexagon {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (H : RightAngledHexagon) (f g : Piece H → Y) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p : Piece H, p.val ∈ hexagonInterior H → f p = g p) :
    ∀ p, f p = g p := by
  let j : Piece H → ThinPartFermi.Plane := fun p => (piecePolygon H p).val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp (piecePolygon H).isEmbedding
  let S : Set (Piece H) := Subtype.val ⁻¹' hexagonInterior H
  have hS : j '' S = interior (polygon H) := by
    have hsub : hexagonInterior H ⊆ range (Subtype.val : Piece H → ℍ) :=
      fun p hp => ⟨⟨p, hexagonInterior_subset H hp⟩, rfl⟩
    calc
      j '' S = coordinates '' (Subtype.val '' S) :=
        (image_image coordinates (Subtype.val : Piece H → ℍ) S).symm
      _ = coordinates '' hexagonInterior H :=
        congrArg (Set.image coordinates) (image_preimage_eq_of_subset hsub)
      _ = interior (polygon H) := coordinates_interior_image H
  have hd (p : Piece H) : p ∈ closure S := by
    rw [hj.closure_eq_preimage_closure_image, hS,
      (polygon_convex H).closure_interior_eq_closure_of_nonempty_interior
        (polygon_interior_nonempty H)]
    exact subset_closure (piecePolygon H p).property
  exact fun p => closure_minimal (fun q hq => h q hq) (isClosed_eq hf hg) (hd p)

end Bolza.PeakComparedSwitchesHexagonInterior

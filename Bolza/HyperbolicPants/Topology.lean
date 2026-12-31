/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing
import Bolza.HyperbolicPolygons.FanCoverage

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.Topology
open Set
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open ThinPartNativeHalfspaces ThinPartFanMeasure
open Bolza.HyperbolicPants.Gluing

theorem region_compact (H : RightAngledHexagon) : IsCompact (region H) := by
  rw [HyperbolicPolygons.FanCoverage.fan_cover]
  exact isCompact_iUnion fun _ => ThinPartTriangleSquare.triangle_compact _ _ _

instance pieceCompact (H : RightAngledHexagon) : CompactSpace (Piece H) :=
  isCompact_iff_compactSpace.mp (region_compact H)

theorem region_pathConnected (H : RightAngledHexagon) : IsPathConnected (region H) := by
  refine ⟨H.vertex 0, vertex_mem_region H 0, ?_⟩
  intro y hy
  refine ⟨⟨⟨pathPoint (H.vertex 0) y, pathPoint_continuous _ _⟩,
    pathPoint_start _ _, pathPoint_end _ _⟩, ?_⟩
  intro t
  apply spoke_subset_region H (vertex_mem_region H 0) hy
  rw [spoke_eq_range]
  exact mem_range_self t

instance pieceConnected (H : RightAngledHexagon) : ConnectedSpace (Piece H) :=
  isConnected_iff_connectedSpace.mp (region_pathConnected H).isConnected

instance pantsCompact (H : RightAngledHexagon) : CompactSpace (Pants H) := by
  refine ⟨?_⟩
  rw [← range_left_union_right H]
  exact (isCompact_range (left_isometry H).continuous).union
    (isCompact_range (right_isometry H).continuous)

instance pantsConnected (H : RightAngledHexagon) : ConnectedSpace (Pants H) := by
  apply connectedSpace_iff_univ.mpr
  rw [← range_left_union_right H]
  let z : seamSet H := Classical.choice (inferInstance : Nonempty (seamSet H))
  have hoverlap : (range (left H) ∩ range (right H)).Nonempty :=
    ⟨left H z.val, ⟨z.val, rfl⟩, ⟨z.val, (seam_identified H z.val z.property).symm⟩⟩
  exact IsConnected.union hoverlap (isConnected_range (left_isometry H).continuous)
    (isConnected_range (right_isometry H).continuous)

end Bolza.HyperbolicPants.Topology

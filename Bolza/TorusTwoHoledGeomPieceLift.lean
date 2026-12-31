/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
public import Bolza.ThetaFamily.OrbitSurface.DoublePieces
import Bolza.HyperbolicPants.HexagonDisk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomPieceLift

open scoped UpperHalfPlane
open Set Topology
open HyperbolicPants.Gluing
open HyperbolicPants.HexagonDisk (piecePolygon polygon)
open HyperbolicPolygons.Hexagon
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap continuous_pieceMap)
open ThetaFamily.Developing.DevelopedCover

private theorem polygon_convex (H : RightAngledHexagon) : Convex ℝ (polygon H) := by
  apply convex_iff_segment_subset.mpr
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [← ThinPartFanTriangles.coordinates_spoke]
  exact image_mono (spoke_subset_region H hp hq)

/-- Lift one of the four original closed hexagons through the developed
cover, starting at any prescribed lift of any prescribed point. -/
theorem exists_piece_lift (H : RightAngledHexagon) (t : Fin 3 → ℝ) (k : Bool × Bool)
    (p : Piece H) (z : ℍ) (hz : (pieceCover H t).pr z = pieceMap H t k p) :
    ∃ F : C(Piece H, ℍ), F p = z ∧ ∀ q, (pieceCover H t).pr (F q) = pieceMap H t k q := by
  let e := piecePolygon H
  letI polygonContractible : ContractibleSpace (polygon H) :=
    (polygon_convex H).contractibleSpace ⟨(e p).val, (e p).property⟩
  letI polygonLocallyPathConnected : LocallyPathConnectedSpace (polygon H) :=
    (polygon_convex H).locallyPathConnectedSpace
  letI pieceSimplyConnected : SimplyConnectedSpace (Piece H) :=
    e.toHomotopyEquiv.simplyConnectedSpace
  letI pieceLocallyPathConnected : LocallyPathConnectedSpace (Piece H) :=
    e.symm.locallyPathConnectedSpace
  let f : C(Piece H, ThetaFamily.Double.Double H t) :=
    ⟨pieceMap H t k, continuous_pieceMap H t k⟩
  obtain ⟨F, ⟨hF, hproj⟩, _⟩ :=
    (pieceCover H t).covering.existsUnique_continuousMap_lifts f p z hz
  exact ⟨F, hF, fun q => congrFun hproj q⟩

end Bolza.TorusTwoHoledGeomPieceLift

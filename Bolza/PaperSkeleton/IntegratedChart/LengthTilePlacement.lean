/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HyperbolicPants.HexagonDisk
import Bolza.ThinPartFanTriangles
import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
import Bolza.ThetaFamily.OrbitSurface.DoublePieces
import Bolza.PeakComparedSwitchesPlacementInteriorSamples
import Bolza.TorusTwoHoledGeomMotionGerms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Choose

/-! Place the four closed hexagons of the theta double in its native cover.
The covering and continuation argument follows the checked dumbbell
placement proof, using the chart of the theta double at each point. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTilePlacement

open Filter Set Topology
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Piece spoke_subset_region vertex_mem_region)
open HyperbolicPants.HexagonDisk (piecePolygon polygon)
open ThetaFamily.Double (Double)
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThetaFamily.DoubleAtlasPieceChart (PieceChart chartTotal chartTotal_on)
open ThetaFamily.Developing.DevelopedCover (DevelopedCover)
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceAtlas pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap continuous_pieceMap)
open PeakComparedSwitchesHexagonInterior (hexagonInterior hexagonInterior_subset
  hexagonInterior_connected eq_on_closed_hexagon)
open PeakComparedSwitchesPlacementInteriorSamples (hexagon_interior_nontrivial)
open TorusTwoHoledGeomMotionGerms (exists_global_positive_motion)
open ThinPartUniformizingAction (nativeSL2)
open scoped UpperHalfPlane MatrixGroups

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

/-- Lift the inclusion of one closed hexagon into the actual developed cover. -/
private theorem exists_piece_lift (D : DevelopedCover (Double H t) (pieceAtlas H t))
    (i : Bool × Bool) :
    ∃ F : C(Piece H, ℍ), ∀ q, D.pr (F q) = pieceMap H t i q := by
  let p : Piece H := ⟨H.vertex 0, vertex_mem_region H 0⟩
  let e := piecePolygon H
  have hConvex : Convex ℝ (polygon H) := by
    apply convex_iff_segment_subset.mpr
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [← ThinPartFanTriangles.coordinates_spoke]
    exact image_mono (spoke_subset_region H hp hq)
  letI : ContractibleSpace (polygon H) :=
    hConvex.contractibleSpace ⟨(e p).val, (e p).property⟩
  letI : LocallyPathConnectedSpace (polygon H) := hConvex.locallyPathConnectedSpace
  letI : SimplyConnectedSpace (Piece H) := e.toHomotopyEquiv.simplyConnectedSpace
  letI : LocallyPathConnectedSpace (Piece H) := e.symm.locallyPathConnectedSpace
  let f : C(Piece H, Double H t) := ⟨pieceMap H t i, continuous_pieceMap H t i⟩
  obtain ⟨z, hz⟩ := D.surjective (f p)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := D.covering.existsUnique_continuousMap_lifts f p z hz
  exact ⟨F, fun q => congrFun hF q⟩

private theorem piece_lift_germ (D : DevelopedCover (Double H t) (pieceAtlas H t))
    (i : Bool × Bool) (F : C(Piece H, ℍ)) (hF : ∀ q, D.pr (F q) = pieceMap H t i q)
    (p : hexagonInterior H) :
    let J (q : hexagonInterior H) : Piece H := ⟨q.val, hexagonInterior_subset H q.property⟩
    ∃ a : SL(2, ℝ), ∀ᶠ q in 𝓝 p, F (J q) = nativeSL2 a (pieceOrientation i.2 q.val) := by
  intro J
  have hJ : Continuous J := continuous_subtypeVal.subtype_mk _
  obtain ⟨C, hc, a, ha⟩ := D.local_mobius (F (J p))
  change PieceChart H t at C
  change D.pr (F (J p)) ∈ C.dom at hc
  change ∀ᶠ w in 𝓝 (F (J p)), chartTotal C (D.pr w) = nativeSL2 a w at ha
  have hCont := (F.continuous.comp hJ)
  have hn : ∀ᶠ q in 𝓝 p, D.pr (F (J q)) ∈ C.dom :=
    (C.isOpen_dom.preimage (D.covering.continuous.comp hCont)).mem_nhds hc
  have hm : ∀ᶠ q in 𝓝 p, chartTotal C (D.pr (F (J q))) = nativeSL2 a (F (J q)) :=
    hCont.continuousAt.tendsto.eventually ha
  obtain ⟨b, hb⟩ := C.pieces i.1 i.2
  refine ⟨a⁻¹ * b, ?_⟩
  filter_upwards [hn, hm] with q hq hmq
  have hdom : pieceMap H t i (J q) ∈ C.dom := hF (J q) ▸ hq
  have he : nativeSL2 a (F (J q)) = nativeSL2 b (pieceOrientation i.2 q.val) :=
    hmq.symm.trans ((congrArg (chartTotal C) (hF (J q))).trans
      ((chartTotal_on C hdom).trans (hb (J q) hdom)))
  rw [map_mul, IsometryEquiv.mul_apply, ← he, map_inv, IsometryEquiv.inv_apply_self]

/-- Each whole closed tile is placed by one positive motion after its
fixed sheet orientation, with the literal projection to the sewn double. -/
theorem exists_placements (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    ∃ a : Bool × Bool → SL(2, ℝ), ∀ i (q : Piece H),
      (pieceCover H t).pr (nativeSL2 (a i) (pieceOrientation i.2 q.val)) =
        pieceMap H t i q := by
  classical
  let D := pieceCover H t
  have place (i : Bool × Bool) : ∃ a : SL(2, ℝ), ∀ q : Piece H,
      D.pr (nativeSL2 a (pieceOrientation i.2 q.val)) = pieceMap H t i q := by
    obtain ⟨F, hF⟩ := exists_piece_lift D i
    let J (q : hexagonInterior H) : Piece H := ⟨q.val, hexagonInterior_subset H q.property⟩
    letI : ConnectedSpace (hexagonInterior H) :=
      isConnected_iff_connectedSpace.mp (hexagonInterior_connected H)
    letI : Nontrivial (hexagonInterior H) := hexagon_interior_nontrivial H
    obtain ⟨p, hp⟩ := (hexagonInterior_connected H).1
    obtain ⟨a, ha⟩ := exists_global_positive_motion (g := fun q => F (J q))
      ((pieceOrientation i.2).injective.comp Subtype.val_injective)
      (⟨p, hp⟩ : hexagonInterior H) (piece_lift_germ D i F hF)
    let m (q : Piece H) := nativeSL2 a (pieceOrientation i.2 q.val)
    have he : ∀ q : Piece H, F q = m q := eq_on_closed_hexagon H F m F.continuous
      ((nativeSL2 a).continuous.comp ((pieceOrientation i.2).continuous.comp continuous_subtypeVal))
      (fun q hq => ha ⟨q.val, hq⟩)
    exact ⟨a, fun q => (congrArg D.pr (he q).symm).trans (hF q)⟩
  choose a ha using place
  exact ⟨a, ha⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTilePlacement

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTilePlacement.exists_placements

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomPieceLift
public import Bolza.ThetaFamily.OrbitSurface.ClosedDouble
import Bolza.TorusTwoHoledGeomMotionGerms
import Bolza.HyperbolicPants.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomPiecePlacement

open scoped UpperHalfPlane MatrixGroups
open Set Filter Topology
open HyperbolicPants.Gluing
open HyperbolicPolygons.Hexagon
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThetaFamily.DoubleAtlasPieceChart (PieceChart chartTotal chartTotal_on)
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap continuous_pieceMap)
open PaperSkeleton.Theta (Lengths Triple)
open ThinPartUniformizingAction (nativeSL2)
open TorusTwoHoledGeomMotionGerms TorusTwoHoledGeomPieceLift

private theorem lift_local_motion {H : RightAngledHexagon} {t : Fin 3 → ℝ} {k : Bool × Bool}
    (F : C(Piece H, ℍ)) (hF : ∀ q, (pieceCover H t).pr (F q) = pieceMap H t k q)
    (p : Piece H) : ∃ a : SL(2, ℝ),
      ∀ᶠ q in 𝓝 p, F q = nativeSL2 a (pieceOrientation k.2 q.val) := by
  obtain ⟨C, hC, a, ha⟩ := (pieceCover H t).local_mobius (F p)
  change PieceChart H t at C
  change (pieceCover H t).pr (F p) ∈ C.dom at hC
  change ∀ᶠ w in 𝓝 (F p), chartTotal C ((pieceCover H t).pr w) = nativeSL2 a w at ha
  rw [hF] at hC
  obtain ⟨b, hb⟩ := C.pieces k.1 k.2
  have hnear : ∀ᶠ q in 𝓝 p, pieceMap H t k q ∈ C.dom :=
    (C.isOpen_dom.preimage (continuous_pieceMap H t k)).mem_nhds hC
  have hformula : ∀ᶠ q in 𝓝 p, chartTotal C ((pieceCover H t).pr (F q)) = nativeSL2 a (F q) :=
    F.continuous.continuousAt.eventually ha
  refine ⟨a⁻¹ * b, (hnear.and hformula).mono ?_⟩
  rintro q ⟨hq, hf⟩
  have hchart : chartTotal C (pieceMap H t k q) = nativeSL2 b (pieceOrientation k.2 q.val) :=
    (chartTotal_on C hq).trans (hb q hq)
  have hval := hchart.symm.trans ((congrArg (chartTotal C) (hF q)).symm.trans hf)
  rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, hval, nativeSL2.map_inv,
    IsometryEquiv.inv_apply_self]

/-- The selected lift of the original hexagon is the restriction of a
single ambient plane isometry, including on its labelled sides. -/
theorem exists_piece_placement (H : RightAngledHexagon) (t : Fin 3 → ℝ) (k : Bool × Bool)
    (p : Piece H) (z : ℍ) (hz : (pieceCover H t).pr z = pieceMap H t k p) :
    ∃ E : ℍ ≃ᵢ ℍ, E p.val = z ∧ ∀ q : Piece H, (pieceCover H t).pr (E q.val) = pieceMap H t k q := by
  obtain ⟨F, hbase, hF⟩ := exists_piece_lift H t k p z hz
  let p₀ : Piece H := ⟨H.vertex 0, vertex_mem_region H 0⟩
  let p₁ : Piece H := ⟨H.vertex 1, vertex_mem_region H 1⟩
  letI pieceNontrivial : Nontrivial (Piece H) :=
    ⟨⟨p₀, p₁, fun h => (by decide +kernel : (0 : Fin 6) ≠ 1)
      (H.injective_vertex (congrArg Subtype.val h))⟩⟩
  obtain ⟨a, ha⟩ := exists_global_positive_motion
    ((pieceOrientation k.2).injective.comp Subtype.val_injective) p (lift_local_motion F hF)
  let E : ℍ ≃ᵢ ℍ := nativeSL2 a * pieceOrientation k.2
  exact ⟨E, (ha p).symm.trans hbase, fun q => (congrArg (pieceCover H t).pr (ha q).symm).trans (hF q)⟩

/-- The pointed placement in the packed surface keeps the original
hexagon inclusion under the homeomorphism to the sewn double. -/
theorem exists_closedDouble_piece_placement (l : Lengths) (t : Triple) (k : Bool × Bool)
    (p : Piece (thetaHexagon l)) (z : ℍ)
    (hz : closedDoubleHomeomorph l t ((closedDoubleSurface l t).projection z) =
      pieceMap (thetaHexagon l) t k p) :
    ∃ E : ℍ ≃ᵢ ℍ, E p.val = z ∧ ∀ q : Piece (thetaHexagon l),
      closedDoubleHomeomorph l t ((closedDoubleSurface l t).projection (E q.val)) =
        pieceMap (thetaHexagon l) t k q := by
  rw [closedDoubleHomeomorph_projection] at hz
  obtain ⟨E, hbase, hE⟩ := exists_piece_placement (thetaHexagon l) t k p z hz
  exact ⟨E, hbase, fun q => (closedDoubleHomeomorph_projection l t _).trans (hE q)⟩

end Bolza.TorusTwoHoledGeomPiecePlacement

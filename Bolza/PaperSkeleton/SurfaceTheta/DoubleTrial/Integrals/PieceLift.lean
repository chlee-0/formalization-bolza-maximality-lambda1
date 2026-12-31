/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Volume

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceLift

open scoped UpperHalfPlane MatrixGroups
open Set Topology Filter MeasureTheory
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing HyperbolicPants.Area HyperbolicPants.HexagonFaces
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Double ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasGeometry
open ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoublePieces ThetaFamily.OrbitSurface.DoubleArea
open ThinPartUniformizingAction (nativeSL2)
open Integrals.Volume

/-- The hexagon sides, including the cuff and seam edges, can be omitted
when integrating the ordinary gradient of a pants function. -/
theorem piece_ae_interior (H : RightAngledHexagon) :
    ∀ᵐ p : Piece H ∂pieceArea H, p.val ∈ interior (region H) := by
  rw [ae_iff]
  change pieceArea H (Subtype.val ⁻¹' (interior (region H))ᶜ) = 0
  rw [pieceArea_eq_volume H (isOpen_interior.measurableSet.compl.preimage
    continuous_subtypeVal.measurable)]
  apply measure_mono_null _ (piece_side_null H)
  rintro z ⟨p, hp, rfl⟩
  by_contra hside
  apply hp
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset ((strictOff_open H ∅).mem_nhds ?_) (fun _ h =>
    mem_region_of_strictOff H ∅ h (by simp))
  intro i _
  have hle : form (coord p.val) (H.line i).outward ≤ 0 := mem_iInter.mp p.property i
  exact lt_of_le_of_ne hle (fun he =>
    hside (mem_iUnion.mpr ⟨i, (mem_side_iff H i p.val).mpr ⟨p.property, he⟩⟩))

/-- On a hexagon interior the actual native projection of a single
hyperbolic motion agrees locally with the indicated pants inclusion.
The motion may reverse orientation when the original hexagon does. -/
theorem exists_piece_lift (l : Lengths) (t : Triple) (b c : Bool)
    (p : Piece (thetaHexagon l)) (hp : p.val ∈ interior (region (thetaHexagon l))) :
    ∃ m : ℍ ≃ᵢ ℍ, ∀ᶠ z in 𝓝 p.val,
      ∀ hz : z ∈ region (thetaHexagon l),
        (closedDoubleSurface l t).projection (m z) =
          half l t b (pieceInclusion (thetaHexagon l) c ⟨z, hz⟩) := by
  let H := thetaHexagon l
  let D := pieceCover H t
  let J := pieceMap H t (b, c)
  obtain ⟨_, A, a, U, ho, hx, _, hchart⟩ := exists_piece_volume_patch D (J p)
  obtain ⟨w, hw, he⟩ := hx
  obtain ⟨s, hs⟩ := A.pieces b c
  let m : ℍ ≃ᵢ ℍ := nativeSL2 (a⁻¹ * s) * pieceOrientation c
  have motion (v : ℍ) : nativeSL2 a (m v) = nativeSL2 s (pieceOrientation c v) := by
    change nativeSL2 a ((nativeSL2 (a⁻¹ * s) * pieceOrientation c) v) = _
    rw [IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply, ← nativeSL2.map_mul]
    simp [← mul_assoc]
  obtain ⟨hd, hchartw⟩ := hchart w hw
  rw [he] at hd hchartw
  have hcoord := ((chartTotal_on A hd).trans (hs p hd)).symm.trans hchartw
  have hm : m p.val = w := (nativeSL2 a).injective ((motion p.val).trans hcoord)
  have hJo : IsOpen (J ⁻¹' A.dom) :=
    A.isOpen_dom.preimage (continuous_pieceMap H t (b, c))
  change IsOpen[TopologicalSpace.induced (Subtype.val : Piece H → ℍ) inferInstance]
    (J ⁻¹' A.dom) at hJo
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hJo
  have hpV : p.val ∈ V := by
    change p ∈ Subtype.val ⁻¹' V
    rwa [hV]
  refine ⟨m, ?_⟩
  have hmU : p.val ∈ m ⁻¹' U := by
    change m p.val ∈ U
    rwa [hm]
  filter_upwards [(ho.preimage m.continuous).mem_nhds hmU, hVo.mem_nhds hpV] with v hv hvV hvR
  let q : Piece H := ⟨v, hvR⟩
  have hq : J q ∈ A.dom := by
    change q ∈ J ⁻¹' A.dom
    rw [← hV]
    exact hvV
  have hde : D.pr (m v) = J q := by
    obtain ⟨hdom, hA⟩ := hchart (m v) hv
    have hEq : A.coord ⟨D.pr (m v), hdom⟩ = A.coord ⟨J q, hq⟩ :=
      ((chartTotal_on A hdom).symm.trans hA).trans ((motion v).trans (hs q hq).symm)
    exact congrArg Subtype.val (A.isOpenEmbedding_coord.injective hEq)
  apply (closedDoubleHomeomorph l t).injective
  rw [closedDoubleHomeomorph_projection]
  exact hde.trans ((closedDoubleHomeomorph l t).apply_symm_apply (J q)).symm

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceLift

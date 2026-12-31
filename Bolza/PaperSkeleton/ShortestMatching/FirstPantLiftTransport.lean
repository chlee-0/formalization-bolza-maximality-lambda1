/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.SeamPathDistance
import Bolza.PaperSkeleton.IsometricLiftMetric
import Bolza.TorusTwoHoledGeomPiecePlacement

/-! Transport the development of the first model pant to the marked surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.ShortestMatching.FirstPantLiftTransport

open Model Theta SeamPathDistance IsometricLift IsometricLiftMetric
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap modelHomeomorph)
open BersDraft.HyperellipticQuotientThetaSwapModel
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Developing.DevelopedCover (DevelopedCover.surjective)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph_projection)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open scoped UpperHalfPlane

/-- The same carrier isometry and quotient marking in the shortest matching
theorem transport both closed pieces of the first pant. -/
theorem nonempty_of_model_development {X : GenusTwo} (h : Hyperelliptic X) (l : Lengths) (t : Triple)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hQ : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (E x))
    (M : Bool → (ℍ ≃ᵢ ℍ))
    (hM : ∀ b (p : Piece (thetaHexagon l)),
      (pieceCover (thetaHexagon l) t).pr (M b p.val) =
        incl (thetaHexagon l) t false (pieceInclusion (thetaHexagon l) b p)) :
    Nonempty (FirstPantLifts Q) := by
  let Y := (closedDoubleFamily l t).val
  let source := intrinsicPseudoMetric X.val
  let target := intrinsicPseudoMetric Y
  let g := @IsometryEquiv.toEquiv X.val.carrier Y.carrier source target E
  let Ei := @IsometryEquiv.symm X.val.carrier Y.carrier source target E
  let e : Y.carrier ≃ₜ X.val.carrier :=
    @IsometryEquiv.toHomeomorph Y.carrier X.val.carrier target source Ei
  have he : @Isometry Y.carrier X.val.carrier target source e :=
    @IsometryEquiv.isometry Y.carrier X.val.carrier target source Ei
  let p₀ : ℍ := UpperHalfPlane.I
  obtain ⟨q₀, hq₀⟩ := projection_surjective X.val (e (Y.projection p₀))
  obtain ⟨L, _, hL, hLi⟩ := exists_liftHomeomorph Y X.val e p₀ q₀ hq₀.symm
  let F : ℍ ≃ᵢ ℍ := { L.toEquiv with isometry_toFun := lift_isometry Y X.val e he L hL hLi }
  refine ⟨⟨fun b => (M b).trans F, ?_⟩⟩
  intro b p
  let z := M b p.val
  have hproj : X.val.projection (F z) = e (Y.projection z) := hL z
  have hE : E (X.val.projection (F z)) = Y.projection z := by
    rw [hproj]
    exact g.apply_symm_apply (Y.projection z)
  have hmodel : modelHomeomorph l t (Y.projection z) =
      incl (thetaHexagon l) t false (pieceInclusion (thetaHexagon l) b p) :=
    (closedDoubleHomeomorph_projection l t z).trans (hM b p)
  apply Q.injective
  rw [Q.apply_symm_apply]
  change pantMap l t (pieceInclusion (thetaHexagon l) b p) =
      Q (project h (X.val.projection (F z)))
  rw [hQ, hE]
  unfold pantMap
  rw [← hmodel, (modelHomeomorph l t).symm_apply_apply]

/-- Both original hexagons of the first pant lift under the same carrier
isometry and quotient marking as in the shortest marked double. -/
theorem nonempty_of_marked_double {X : GenusTwo} (h : Hyperelliptic X) (l : Lengths) (t : Triple)
    (E : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hQ : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (E x)) :
    Nonempty (FirstPantLifts Q) := by
  classical
  let H := thetaHexagon l
  let p₀ : Piece H := ⟨H.vertex 0, vertex_mem_region H 0⟩
  have hplacement (b : Bool) : ∃ M : ℍ ≃ᵢ ℍ, ∀ p : Piece H,
      (pieceCover H t).pr (M p.val) =
        incl H t false (pieceInclusion H b p) := by
    obtain ⟨z, hz⟩ := (pieceCover H t).surjective (pieceMap H t (false, b) p₀)
    obtain ⟨M, _, hM⟩ :=
      TorusTwoHoledGeomPiecePlacement.exists_piece_placement H t (false, b) p₀ z hz
    exact ⟨M, hM⟩
  choose M hM using hplacement
  exact nonempty_of_model_development h l t E Q hQ M hM

end Bolza.PaperSkeleton.ShortestMatching.FirstPantLiftTransport

#print axioms Bolza.PaperSkeleton.ShortestMatching.FirstPantLiftTransport.nonempty_of_model_development
#print axioms Bolza.PaperSkeleton.ShortestMatching.FirstPantLiftTransport.nonempty_of_marked_double

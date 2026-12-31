/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HyperbolicPants.Topology
import Bolza.PaperSkeleton.IsometricLift
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.ThetaFamily.OrbitSurface.ClosedDouble
import Bolza.ThetaFamily.OrbitSurface.DoublePieces

/-! Covering-space comparison for the sewn length map on the actual
closed theta surfaces. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMapLift

open PaperSkeleton.Model
open PaperSkeleton.ClosedGeodesicsLoops (projection_covering projection_invariant)
open PaperSkeleton.IsometricLift (exists_liftHomeomorph)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Piece vertex_mem_region)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover thetaHexagon)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThinPartUniformizingAction (nativeSL2)
open scoped UpperHalfPlane MatrixGroups

/-- Once the projected maps agree, a single positive deck motion aligns
their continuous lifts over the whole connected hexagon. -/
theorem piece_agreement (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (U : ℍ ≃ₜ ℍ) (hU : ∀ z, Y.projection (U z) = F (X.projection z))
    {H J : RightAngledHexagon} (L : Piece H ≃ₜ Piece J) (A B : ℍ ≃ᵢ ℍ)
    (hProj : ∀ p : Piece H, Y.projection (B (L p).val) = F (X.projection (A p.val))) :
    ∃ a : SL(2, ℝ), ∀ p : Piece H, U (A p.val) = nativeSL2 a (B (L p).val) := by
  let p₀ : Piece H := ⟨H.vertex 0, vertex_mem_region H 0⟩
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck Y _ _).mp ((hProj p₀).trans (hU _).symm)
  let v : Piece H → ℍ := fun p => U (A p.val)
  let w : Piece H → ℍ := fun p => (g : ℍ ≃ᵢ ℍ) (B (L p).val)
  have hv : Continuous v := U.continuous.comp (A.continuous.comp continuous_subtype_val)
  have hw : Continuous w := (g : ℍ ≃ᵢ ℍ).continuous.comp
    (B.continuous.comp (continuous_subtype_val.comp L.continuous))
  have hcomp : Y.projection ∘ v = Y.projection ∘ w := by
    funext p
    exact (hU _).trans ((projection_invariant Y g _).trans (hProj p)).symm
  have hEq := (projection_covering Y).eq_of_comp_eq hv hw hcomp p₀ hg.symm
  obtain ⟨a, ha⟩ := Y.orientation g
  refine ⟨a, fun p => ?_⟩
  rw [ha]
  exact congrFun hEq p

/-- The actual lift of a sewn comparison agrees with the piece comparison
in each supplied placement. The target placement may be shifted by a
different positive deck motion on each of the four pieces. -/
theorem exists_lift_on_pieces (l m : Lengths) (t u : Triple)
    (F : ThetaFamily.Double.Double (thetaHexagon l) t ≃ₜ
      ThetaFamily.Double.Double (thetaHexagon m) u)
    (L : Piece (thetaHexagon l) ≃ₜ Piece (thetaHexagon m))
    (hF : ∀ i p, F (pieceMap (thetaHexagon l) t i p) = pieceMap (thetaHexagon m) u i (L p))
    (A B : Bool × Bool → (ℍ ≃ᵢ ℍ))
    (hA : ∀ i (p : Piece (thetaHexagon l)), (pieceCover (thetaHexagon l) t).pr (A i p.val) =
      pieceMap (thetaHexagon l) t i p)
    (hB : ∀ i (q : Piece (thetaHexagon m)), (pieceCover (thetaHexagon m) u).pr (B i q.val) =
      pieceMap (thetaHexagon m) u i q) :
    ∃ (U : ℍ ≃ₜ ℍ) (a : Bool × Bool → SL(2, ℝ)),
      (∀ z, (pieceCover (thetaHexagon m) u).pr (U z) = F ((pieceCover (thetaHexagon l) t).pr z)) ∧
      ∀ i (p : Piece (thetaHexagon l)), U (A i p.val) = nativeSL2 (a i) (B i (L p).val) := by
  classical
  let X := closedDoubleSurface l t
  let Y := closedDoubleSurface m u
  let E := ((closedDoubleHomeomorph l t).trans F).trans (closedDoubleHomeomorph m u).symm
  obtain ⟨b, hb⟩ := projection_surjective Y (E (X.projection UpperHalfPlane.I))
  obtain ⟨U, _, hU, _⟩ := exists_liftHomeomorph X Y E UpperHalfPlane.I b hb.symm
  have hpr (z : ℍ) : (pieceCover (thetaHexagon m) u).pr (U z) =
      F ((pieceCover (thetaHexagon l) t).pr z) := by
    rw [← closedDoubleHomeomorph_projection, hU]
    change (closedDoubleHomeomorph m u)
      ((closedDoubleHomeomorph m u).symm (F (closedDoubleHomeomorph l t (X.projection z)))) = _
    rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection]
  have hProj (i : Bool × Bool) (p : Piece (thetaHexagon l)) :
      Y.projection (B i (L p).val) = E (X.projection (A i p.val)) := by
    apply (closedDoubleHomeomorph m u).injective
    change (closedDoubleHomeomorph m u) (Y.projection (B i (L p).val)) =
      (closedDoubleHomeomorph m u) ((closedDoubleHomeomorph m u).symm
        (F (closedDoubleHomeomorph l t (X.projection (A i p.val)))))
    rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection,
      closedDoubleHomeomorph_projection, hA, hB, hF]
  choose a ha using fun i => piece_agreement X Y E U hU L (A i) (B i) (hProj i)
  exact ⟨U, a, hpr, ha⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthMapLift

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapLift.piece_agreement
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMapLift.exists_lift_on_pieces

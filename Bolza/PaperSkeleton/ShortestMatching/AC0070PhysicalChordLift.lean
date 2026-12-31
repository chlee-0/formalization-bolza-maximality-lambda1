/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IsometricLiftMetric
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereThetaFibers
import Bolza.TorusTwoHoledGeomPiecePlacement
import Bolza.HyperbolicPants.Segments
import Batteries.Tactic.OpenPrivate
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
import Bolza.TorusTwoHoledGeomMotionGerms
import Bolza.HyperbolicPants.Topology

/-! The two pieces must be lifted through the same seam. Separate pointed
placements of the pieces agree along the actual seam by covering uniqueness. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordLift

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
open Model Theta
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open HyperbolicPants.Segments
open HyperbolicPants.Topology (pieceConnected)
open ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open ThetaFamily.DoubleAtlasTransition (positive_agree_two)
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover thetaHexagon)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleHomeomorph_projection)
open ThetaFamily.Reflection (reflect reflectionMatrix conjugation)
open ThetaFamily.ReflectionNormal (reflect_fixed)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThinPartUniformizingAction (nativeSL2)
open TorusTwoHoledGeomPieceLift (exists_piece_lift)
open TorusTwoHoledGeomMotionGerms (exists_global_positive_motion)
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap modelHomeomorph)
open BersDraft.HyperellipticQuotientThetaSwapModel (thetaHyperelliptic)
open IsometricLift IsometricLiftMetric
open private lift_local_motion from Bolza.TorusTwoHoledGeomPiecePlacement

private theorem piece_nontrivial (H : RightAngledHexagon) : Nontrivial (Piece H) :=
  ⟨⟨⟨H.vertex 0, vertex_mem_region H 0⟩, ⟨H.vertex 1, vertex_mem_region H 1⟩,
    fun h => (by decide +kernel : (0 : Fin 6) ≠ 1)
      (H.injective_vertex (congrArg (fun p : Piece H => p.val) h))⟩⟩

private theorem piece_lift_germs {H : RightAngledHexagon} {t : Triple} (b : Bool)
    (F : C(Piece H, ℍ))
    (hF : ∀ q, (pieceCover H t).pr (F q) = pieceMap H t (false, b) q) (p : Piece H) :
    ∃ a : SL(2, ℝ), ∀ᶠ q in 𝓝 p, F q = nativeSL2 a (pieceOrientation b q.val) :=
  @lift_local_motion H t (false, b) F hF p

set_option maxHeartbeats 350000 in
private theorem lift_motion {H : RightAngledHexagon} {t : Triple} (b : Bool)
    (p : Piece H) (F : C(Piece H, ℍ))
    (hF : ∀ q, (pieceCover H t).pr (F q) = pieceMap H t (false, b) q) :
    ∃ a : SL(2, ℝ), ∀ q : Piece H, F q = nativeSL2 a (pieceOrientation b q.val) := by
  letI pieceInhabited : Nontrivial (Piece H) := piece_nontrivial H
  letI pieceConn : ConnectedSpace (Piece H) := pieceConnected H
  have hinj : Function.Injective (fun q : Piece H => pieceOrientation b q.val) :=
    (pieceOrientation b).injective.comp Subtype.val_injective
  exact exists_global_positive_motion (T := Piece H) (g := ⇑F) hinj p
    (piece_lift_germs (t := t) b F hF)

private theorem same_projection_at_seam (H : RightAngledHexagon) (t : Triple) (i : Fin 3)
    (p : Piece H) (hp : p.val ∈ H.side (seamIndex i)) :
    pieceMap H t (false, false) p = pieceMap H t (false, true) p :=
  congrArg (incl H t false) (seam_identified H p (mem_iUnion.mpr ⟨i, hp⟩))

private theorem lift_agree_at_end (H : RightAngledHexagon) (t : Triple) (i : Fin 3)
    (F G : C(Piece H, ℍ))
    (hF : ∀ q, (pieceCover H t).pr (F q) = pieceMap H t (false, false) q)
    (hG : ∀ q, (pieceCover H t).pr (G q) = pieceMap H t (false, true) q)
    (p q : Piece H) (hp : p.val = H.vertex (seamIndex i))
    (hq : q.val = H.vertex (seamIndex i + 1)) (hstart : F p = G p) : F q = G q := by
  let c := segmentPoint H p q
  have hpc : ∀ u : unitInterval, (c u).val ∈ H.side (seamIndex i) := by
    intro u
    have hm := segmentPoint_mem H p q u
    rw [hp, hq] at hm
    exact hm
  have hproj : (pieceCover H t).pr ∘ (F ∘ c) = (pieceCover H t).pr ∘ (G ∘ c) := by
    funext u
    change (pieceCover H t).pr (F (c u)) = (pieceCover H t).pr (G (c u))
    rw [hF, hG]
    exact same_projection_at_seam H t i _ (hpc u)
  have hsame := (pieceCover H t).covering.eq_of_comp_eq
    (F.continuous.comp (segmentPoint_continuous H p q))
    (G.continuous.comp (segmentPoint_continuous H p q)) hproj (0 : unitInterval)
    (by simpa only [Function.comp_apply, c, segmentPoint_zero] using hstart)
  simpa only [Function.comp_apply, c, segmentPoint_one] using congrFun hsame (1 : unitInterval)

/-- One plane motion develops both closed pieces of the first pant,
using reflection in the specified seam for the second piece. -/
theorem exists_aligned_model_lift (H : RightAngledHexagon) (t : Triple) (i : Fin 3) :
    ∃ M : ℍ ≃ᵢ ℍ,
      (∀ p : Piece H, (pieceCover H t).pr (M p.val) = pieceMap H t (false, false) p) ∧
      (∀ p : Piece H, (pieceCover H t).pr (M (reflect (H.line (seamIndex i)) p.val)) =
        pieceMap H t (false, true) p) := by
  let p : Piece H := ⟨H.vertex (seamIndex i), vertex_mem_region H _⟩
  let q : Piece H := ⟨H.vertex (seamIndex i + 1), vertex_mem_region H _⟩
  let J := H.line (seamIndex i)
  have hp : p.val ∈ H.side (seamIndex i) := vertex_mem_side_start H _
  obtain ⟨z, hz⟩ := (pieceCover H t).surjective (pieceMap H t (false, false) p)
  obtain ⟨F, hf, hfproj⟩ := exists_piece_lift H t (false, false) p z hz
  obtain ⟨G, hg, hgproj⟩ := exists_piece_lift H t (false, true) p z
    (hz.trans (same_projection_at_seam H t i p hp))
  have hstart := hf.trans hg.symm
  have hfinish := lift_agree_at_end H t i F G hfproj hgproj p q rfl rfl hstart
  obtain ⟨a, ha⟩ := lift_motion false p F hfproj
  obtain ⟨b, hb⟩ := lift_motion true p G hgproj
  have hsame (v : Piece H) (hv : v.val ∈ J.carrier) (he : F v = G v) :
      nativeSL2 (a * reflectionMatrix J) (conjugation v.val) =
        nativeSL2 b (conjugation v.val) := by
    rw [map_mul, IsometryEquiv.mul_apply]
    change nativeSL2 a (reflect J v.val) = _
    rw [reflect_fixed _ hv]
    exact (ha v).symm.trans (he.trans (hb v))
  have hpq : p.val ≠ q.val := fun h => (H.length_pos (seamIndex i)).ne' (dist_eq_zero.mpr h)
  have hab := positive_agree_two (a * reflectionMatrix J) b (conjugation.injective.ne hpq)
    (hsame p (H.start_mem (seamIndex i)) hstart)
    (hsame q (H.end_mem (seamIndex i)) hfinish)
  refine ⟨nativeSL2 a, fun v => (congrArg (pieceCover H t).pr (ha v).symm).trans (hfproj v), ?_⟩
  intro v
  have hread := congrArg (fun E : ℍ ≃ᵢ ℍ => E (conjugation v.val)) hab
  rw [map_mul, IsometryEquiv.mul_apply] at hread
  change nativeSL2 a (reflect J v.val) = nativeSL2 b (conjugation v.val) at hread
  rw [hread]
  exact (congrArg (pieceCover H t).pr (hb v).symm).trans (hgproj v)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the common developed seam to the original surface through
the carrier isometry of the ordered marked double. -/
theorem exists_aligned_marked_lift {X : GenusTwo} {h : Hyperelliptic X} {l : Lengths}
    {t : Triple} (E : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val))
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hQ : ∀ x, Q (project h x) = project (thetaHyperelliptic l t) (E x))
    (i : Fin 3) :
    let H := thetaHexagon l
    ∃ M : ℍ ≃ᵢ ℍ,
      (∀ p : Piece H, Q (projectCover h (M p.val)) = pantMap l t (left H p)) ∧
      (∀ p : Piece H, Q (projectCover h (M (reflect (H.line (seamIndex i)) p.val))) =
        pantMap l t (right H p)) := by
  let H := thetaHexagon l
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
  obtain ⟨U, _, hU, hUi⟩ := exists_liftHomeomorph Y X.val e p₀ q₀ hq₀.symm
  let V : ℍ ≃ᵢ ℍ := { U.toEquiv with isometry_toFun := lift_isometry Y X.val e he U hU hUi }
  obtain ⟨M, hM₀, hM₁⟩ := exists_aligned_model_lift H t i
  have hread (z : ℍ) (p : Pants H)
      (hz : (pieceCover H t).pr z = incl H t false p) :
      Q (projectCover h (V z)) = pantMap l t p := by
    have hproj : X.val.projection (V z) = e (Y.projection z) := hU z
    have hE : E (X.val.projection (V z)) = Y.projection z := by
      rw [hproj]
      exact g.apply_symm_apply (Y.projection z)
    have hmodel : modelHomeomorph l t (Y.projection z) = incl H t false p :=
      (closedDoubleHomeomorph_projection l t z).trans hz
    change Q (project h (X.val.projection (V z))) = _
    rw [hQ, hE]
    unfold pantMap
    rw [← hmodel, (modelHomeomorph l t).symm_apply_apply]
  exact ⟨M.trans V, fun p => hread _ _ (hM₀ p), fun p => hread _ _ (hM₁ p)⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordLift

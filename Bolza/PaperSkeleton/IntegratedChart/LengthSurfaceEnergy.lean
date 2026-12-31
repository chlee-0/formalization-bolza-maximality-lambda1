/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy
import Bolza.PaperSkeleton.IntegratedChart.LengthMapLift
import Bolza.PaperSkeleton.IntegratedChart.LengthTile
import Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain
import Bolza.PaperSkeleton.IntegratedChart.LengthTilePlacement
import Bolza.PaperSkeleton.IntegratedChart.LengthLiftRegularity

/-! The length comparison on the closed theta surfaces at fixed twist
ratios. The same lift supplies the coefficient bound on the plane and the
distortion integral on a fundamental domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy

open MeasureTheory Set
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.FanCoverage (orientation)
open HyperbolicPants.Gluing (Piece cuffIndex left right)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceOrientation)
open ThetaFamily.Dumbbell.DistortionDouble (doubleHomeomorph_left doubleHomeomorph_right)
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover thetaHexagon thetaHexagon_orientation)
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open LengthMap (EnergyOn ae_of_tiles exists_length_map_on_tiles lengthSum ofLen)
open LengthMapLift (exists_lift_on_pieces piece_agreement)
open LengthTileDomain (motion tile tiles_aedisjoint tiles_fundamental translates_cover)
open LengthTilePlacement (exists_placements)
open PeakMarkedChart.Deck (Lift)
open LengthLiftRegularity (lift_lipschitz_of_tiles locally_lipschitz_expression)
open scoped UpperHalfPlane MatrixGroups NNReal Topology

private theorem tile_lipschitz {H J : HyperbolicPolygons.Hexagon.RightAngledHexagon}
    (L : Piece H → Piece J) (A B : ℍ ≃ᵢ ℍ) (U : ℍ → ℍ) {C : ℝ≥0}
    (hL : LipschitzWith C L) (hU : ∀ p : Piece H, U (A p.val) = B (L p).val) :
    LipschitzOnWith C U (A '' region H) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [hU ⟨p, hp⟩, hU ⟨q, hq⟩, B.dist_eq, A.dist_eq]
  exact hL.dist_le_mul ⟨p, hp⟩ ⟨q, hq⟩

/-- Translate the lift equation on the sewn doubles to the native surfaces. -/
theorem lift_projection (l m : Lengths) (t u : Triple)
    (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon m) u) (U : ℍ ≃ₜ ℍ)
    (hU : ∀ z, (pieceCover (thetaHexagon m) u).pr (U z) =
      F ((pieceCover (thetaHexagon l) t).pr z)) (z : ℍ) :
    (closedDoubleSurface m u).projection (U z) =
      (((closedDoubleHomeomorph l t).trans F).trans (closedDoubleHomeomorph m u).symm)
        ((closedDoubleSurface l t).projection z) := by
  let X := closedDoubleSurface l t
  let Y := closedDoubleSurface m u
  apply (closedDoubleHomeomorph m u).injective
  change (closedDoubleHomeomorph m u) (Y.projection (U z)) =
      (closedDoubleHomeomorph m u) ((closedDoubleHomeomorph m u).symm
        (F (closedDoubleHomeomorph l t (X.projection z))))
  rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection,
    closedDoubleHomeomorph_projection]
  exact hU z

/-- The same sewn lift is locally Lipschitz in the plane when its piece
map and inverse are Lipschitz on the two closed hexagons. -/
theorem locally_lipschitz_of_piece_lift (l m : Lengths) (t u : Triple)
    (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon m) u)
    (L : Piece (thetaHexagon l) ≃ₜ Piece (thetaHexagon m)) (U : ℍ ≃ₜ ℍ)
    (a b d : Bool × Bool → SL(2, ℝ)) {C C' : ℝ≥0}
    (hLip : LipschitzWith C L) (hLip' : LipschitzWith C' L.symm)
    (hFpiece : ∀ i p, F (pieceMap (thetaHexagon l) t i p) = pieceMap (thetaHexagon m) u i (L p))
    (ha : ∀ i (p : Piece (thetaHexagon l)), (pieceCover (thetaHexagon l) t).pr (motion a i p.val) =
      pieceMap (thetaHexagon l) t i p)
    (hb : ∀ i (q : Piece (thetaHexagon m)), (pieceCover (thetaHexagon m) u).pr (motion b i q.val) =
      pieceMap (thetaHexagon m) u i q)
    (hMap : ∀ i (p : Piece (thetaHexagon l)), U (motion a i p.val) = nativeSL2 (d i) (motion b i (L p).val))
    (hLift : ∀ z, (closedDoubleSurface m u).projection (U z) =
      (((closedDoubleHomeomorph l t).trans F).trans (closedDoubleHomeomorph m u).symm)
        ((closedDoubleSurface l t).projection z)) :
    ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s := by
  let K := thetaHexagon l
  let K' := thetaHexagon m
  let X := closedDoubleSurface l t
  let Y := closedDoubleSurface m u
  let M := ((closedDoubleHomeomorph l t).trans F).trans (closedDoubleHomeomorph m u).symm
  have hCompact (i : Bool × Bool) : IsCompact (tile K a i) :=
    (HyperbolicPants.Topology.region_compact K).image (motion a i).continuous
  let L₀ : Lift M := ⟨U, hLift⟩
  have hForward : LipschitzWith C U := by
    refine lift_lipschitz_of_tiles L₀ (tile K a) hCompact ?_ ?_
    · intro z
      obtain ⟨g, i, p, hp⟩ := translates_cover (t := t) ha z
      exact ⟨g, i, motion a i p.val, ⟨p.val, p.property, rfl⟩, hp⟩
    · intro i
      exact tile_lipschitz L (motion a i) (nativeSL2 (d i) * motion b i) U hLip
        (hMap i)
  have hInverseLift (z : ℍ) : X.projection (U.symm z) = M.symm (Y.projection z) := by
    apply M.injective
    rw [M.apply_symm_apply, ← hLift, U.apply_symm_apply]
  have hProjectedBase (i : Bool × Bool) (p : Piece K) :
      Y.projection (motion b i (L p).val) = M (X.projection (motion a i p.val)) := by
    apply (closedDoubleHomeomorph m u).injective
    change (closedDoubleHomeomorph m u) (Y.projection (motion b i (L p).val)) =
      (closedDoubleHomeomorph m u) ((closedDoubleHomeomorph m u).symm
        (F (closedDoubleHomeomorph l t (X.projection (motion a i p.val)))))
    rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection,
      closedDoubleHomeomorph_projection]
    exact (hb i (L p)).trans (((congrArg F (ha i p)).trans (hFpiece i p)).symm)
  let L₁ : Lift M.symm := ⟨U.symm, hInverseLift⟩
  have hBackward : LipschitzWith C' U.symm := by
    refine lift_lipschitz_of_tiles L₁ (tile K' b)
      (fun i => (HyperbolicPants.Topology.region_compact K').image
        (motion b i).continuous) ?_ ?_
    · intro z
      obtain ⟨g, i, p, hp⟩ := translates_cover (t := u) hb z
      exact ⟨g, i, motion b i p.val, ⟨p.val, p.property, rfl⟩, hp⟩
    · intro i
      have hProjectedInverse (q : Piece K') :
          X.projection (motion a i (L.symm q).val) = M.symm (Y.projection (motion b i q.val)) := by
        simpa only [L.apply_symm_apply, M.symm_apply_apply] using
          (congrArg M.symm (hProjectedBase i (L.symm q))).symm
      obtain ⟨c, hc⟩ := piece_agreement Y X M.symm U.symm hInverseLift L.symm
        (motion b i) (motion a i) hProjectedInverse
      exact tile_lipschitz L.symm (motion b i) (nativeSL2 c * motion a i) U.symm hLip' hc
  exact locally_lipschitz_expression U hForward hBackward

/-- On the supplied positive labelled theta hexagons, the sewn length lift
has the geometric length energy and a strict coefficient bound. -/
theorem exists_regular_length_surface_energy (l m : Lengths) (t : Triple)
    (hl : ∀ i, l.val i ≤ 3.51) (hm : ∀ i, m.val i ≤ 3.51)
    (ol : 0 < orientation (thetaHexagon l)) (om : 0 < orientation (thetaHexagon m)) :
    let u := fun i => period (thetaHexagon m) i / period (thetaHexagon l) i * t i
    letI := ThinPartAmbientCharts.action (pieceCover (thetaHexagon l) t).G
    ∃ (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon m) u)
      (U : ℍ ≃ₜ ℍ) (k : ℝ) (T : Set ℍ),
      (∀ z, (pieceCover (thetaHexagon m) u).pr (U z) =
        F ((pieceCover (thetaHexagon l) t).pr z)) ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      0 < k ∧ k < 1 ∧ IsCompact T ∧
      IsFundamentalDomain (pieceCover (thetaHexagon l) t).G T (volume : Measure ℍ) ∧
      (∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
        0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k) ∧
      EnergyOn k (lengthSum (ofLen l.val l.property hl) (ofLen m.val m.property hm)) U T := by
  classical
  intro u
  let K := thetaHexagon l
  let K' := thetaHexagon m
  let H := ofLen l.val l.property hl
  let J := ofLen m.val m.property hm
  let D := pieceCover K t
  let E := pieceCover K' u
  letI := ThinPartAmbientCharts.action D.G
  letI : Countable D.G := SpectralTrace.NativeFundamentalDomain.countable D.G D.localDisjoint
  have hK (i) : K.length (cuffIndex i) = H.a i :=
    HyperbolicPants.Lengths.hexagon_length l.val l.property i
  have hK' (i) : K'.length (cuffIndex i) = J.a i :=
    HyperbolicPants.Lengths.hexagon_length m.val m.property i
  obtain ⟨k, C, C', hk, hk', hmap⟩ := exists_length_map_on_tiles H J
  obtain ⟨L, hSide, hSeam, hDist, hLip, hLip', hTile⟩ := hmap K K' hK hK' ol om
  obtain ⟨F, hF⟩ := LengthMapSewing.exists_sewn_homeomorph L hSeam
    (LengthMapSewing.half_apply L hSide hDist) t
  have hFpiece (i : Bool × Bool) (p : Piece K) :
      F (pieceMap K t i p) = pieceMap K' u i (L p) := by
    rcases i with ⟨j, c⟩
    cases c
    · simpa only [pieceMap, Function.comp_apply, pieceInclusion, doubleHomeomorph_left] using
        hF j (left K p)
    · simpa only [pieceMap, Function.comp_apply, pieceInclusion, doubleHomeomorph_right] using
        hF j (right K p)
  obtain ⟨a, ha⟩ := exists_placements K t
  obtain ⟨b, hb⟩ := exists_placements K' u
  obtain ⟨U, d, hU, hMap⟩ :=
    exists_lift_on_pieces l m t u F L hFpiece (motion a) (motion b) ha hb
  have hEnergy (i : Bool × Bool) :
      EnergyOn k (1 / 4 * lengthSum H J) U (tile K a i) := by
    change EnergyOn k (1 / 4 * lengthSum H J) U
      ((nativeSL2 (a i) ∘ pieceOrientation i.2) '' region K)
    apply hTile i.2 (a i) (d i * b i) U
    intro p
    simpa only [motion, IsometryEquiv.mul_apply, nativeSL2.map_mul] using hMap i p
  have hCompact (i : Bool × Bool) : IsCompact (tile K a i) :=
    (HyperbolicPants.Topology.region_compact K).image (motion a i).continuous
  have hSum := EnergyOn.iUnion (fun i => (hCompact i).isClosed.measurableSet)
    (tiles_aedisjoint (t := t) ha) hEnergy
  have hQuarter : (Fintype.card (Bool × Bool) : ℝ) * (1 / 4 * lengthSum H J) =
      lengthSum H J := by
    norm_num [Fintype.card_prod, Fintype.card_bool] <;> ring
  have hTotal : EnergyOn k (lengthSum H J) U (⋃ i, tile K a i) := by
    rw [hQuarter] at hSum
    exact hSum
  let X := closedDoubleSurface l t
  let Y := closedDoubleSurface m u
  let M := ((closedDoubleHomeomorph l t).trans F).trans (closedDoubleHomeomorph m u).symm
  have hLift := lift_projection l m t u F U hU
  have hRegular := locally_lipschitz_of_piece_lift l m t u F L U a b d
    hLip hLip' hFpiece ha hb hMap hLift
  choose g hg using D.positive
  let S (j : D.G × (Bool × Bool)) : Set ℍ :=
    (nativeSL2 (g j.1 * a j.2) ∘ pieceOrientation j.2.2) '' region K
  have hCover : ⋃ j, S j = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨γ, i, p, hp⟩ := translates_cover (t := t) ha z
    refine mem_iUnion.mpr ⟨⟨γ, i⟩, p.val, p.property, ?_⟩
    simpa only [Function.comp_apply, nativeSL2.map_mul, IsometryEquiv.mul_apply, hg, motion] using hp
  have hTranslated (j : D.G × (Bool × Bool)) :
      EnergyOn k (1 / 4 * lengthSum H J) U (S j) := by
    let A := nativeSL2 (g j.1 * a j.2) * pieceOrientation j.2.2
    have hA (p : Piece K) : D.pr (A p.val) = pieceMap K t j.2 p := by
      have hDeck : A p.val = (j.1 : ℍ ≃ᵢ ℍ) (motion a j.2 p.val) := by
        simp only [A, nativeSL2.map_mul, IsometryEquiv.mul_apply, hg, motion]
      rw [hDeck]
      exact ((D.fiber_eq _ _).mpr ⟨j.1, rfl⟩).symm.trans (ha j.2 p)
    have hProjected (p : Piece K) : Y.projection (motion b j.2 (L p).val) =
        M (X.projection (A p.val)) := by
      apply (closedDoubleHomeomorph m u).injective
      change (closedDoubleHomeomorph m u) (Y.projection (motion b j.2 (L p).val)) =
        (closedDoubleHomeomorph m u) ((closedDoubleHomeomorph m u).symm
          (F (closedDoubleHomeomorph l t (X.projection (A p.val)))))
      rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection,
        closedDoubleHomeomorph_projection]
      change E.pr (nativeSL2 (b j.2) (pieceOrientation j.2.2 (L p).val)) =
        F (D.pr (A p.val))
      exact (hb j.2 (L p)).trans
        (((congrArg F (hA p)).trans (hFpiece j.2 p)).symm)
    obtain ⟨c, hc⟩ := piece_agreement X Y M U hLift L A (motion b j.2) hProjected
    change EnergyOn k (1 / 4 * lengthSum H J) U
      ((nativeSL2 (g j.1 * a j.2) ∘ pieceOrientation j.2.2) '' region K)
    apply hTile j.2.2 (g j.1 * a j.2) (c * b j.2) U
    intro p
    simpa only [A, motion, nativeSL2.map_mul, IsometryEquiv.mul_apply] using hc p
  exact ⟨F, U, k, ⋃ i, tile K a i, hU, hRegular, hk, hk', isCompact_iUnion hCompact,
    tiles_fundamental ha, ae_of_tiles hCover hTranslated, hTotal⟩

/-- On the supplied positive labelled theta hexagons, the sewn length lift
has the geometric length energy and a strict coefficient bound. -/
theorem exists_length_surface_energy (l m : Lengths) (t : Triple)
    (hl : ∀ i, l.val i ≤ 3.51) (hm : ∀ i, m.val i ≤ 3.51)
    (ol : 0 < orientation (thetaHexagon l)) (om : 0 < orientation (thetaHexagon m)) :
    let u := fun i => period (thetaHexagon m) i / period (thetaHexagon l) i * t i
    letI := ThinPartAmbientCharts.action (pieceCover (thetaHexagon l) t).G
    ∃ (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon m) u)
      (U : ℍ ≃ₜ ℍ) (k : ℝ) (T : Set ℍ),
      (∀ z, (pieceCover (thetaHexagon m) u).pr (U z) =
        F ((pieceCover (thetaHexagon l) t).pr z)) ∧
      0 < k ∧ k < 1 ∧ IsCompact T ∧
      IsFundamentalDomain (pieceCover (thetaHexagon l) t).G T (volume : Measure ℍ) ∧
      (∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
        0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k) ∧
      EnergyOn k (lengthSum (ofLen l.val l.property hl) (ofLen m.val m.property hm)) U T := by
  obtain ⟨F, U, k, T, hU, _, h⟩ := exists_regular_length_surface_energy l m t hl hm ol om
  exact ⟨F, U, k, T, hU, h⟩

/-- The positively oriented theta hexagons supply both orientation inputs
for the regular sewn length comparison. -/
theorem exists_regular_theta_length_lift (l m : Lengths) (t : Triple)
    (hl : ∀ i, l.val i ≤ 3.51) (hm : ∀ i, m.val i ≤ 3.51) :
    let u := fun i => period (thetaHexagon m) i / period (thetaHexagon l) i * t i
    letI := ThinPartAmbientCharts.action (pieceCover (thetaHexagon l) t).G
    ∃ (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon m) u)
      (U : ℍ ≃ₜ ℍ) (k : ℝ) (T : Set ℍ),
      (∀ z, (pieceCover (thetaHexagon m) u).pr (U z) =
        F ((pieceCover (thetaHexagon l) t).pr z)) ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      0 < k ∧ k < 1 ∧ IsCompact T ∧
      IsFundamentalDomain (pieceCover (thetaHexagon l) t).G T (volume : Measure ℍ) ∧
      (∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
        0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k) ∧
      EnergyOn k (lengthSum (ofLen l.val l.property hl) (ofLen m.val m.property hm)) U T :=
  exists_regular_length_surface_energy l m t hl hm
    (thetaHexagon_orientation l) (thetaHexagon_orientation m)

end Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy.exists_length_surface_energy
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy.exists_regular_length_surface_energy
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy.exists_regular_theta_length_lift

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy.locally_lipschitz_of_piece_lift
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy.lift_projection

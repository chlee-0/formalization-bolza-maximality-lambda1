/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthSurfaceEnergy
import Bolza.PaperSkeleton.IntegratedChart.LengthMapReflection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The length-map witness keeps the seam-equivariant pants map and the
tile equations for the particular lift whose energy is computed. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLengthWitness

open MeasureTheory Set
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (Piece cuffIndex left right seamSet)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceOrientation)
open ThetaFamily.Dumbbell.DistortionDouble
  (doubleHomeomorph doubleHomeomorph_left doubleHomeomorph_right)
open ThetaFamily.OrbitSurface.ConcreteAtlas (pieceCover thetaHexagon thetaHexagon_orientation)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection seamReflection_incl)
open ThinPartUniformizingAction (nativeSL2)
open LengthMap (EnergyOn ofLen lengthSum exists_length_map_on_tiles)
open LengthTileDomain (motion tile tiles_aedisjoint tiles_fundamental)
open LengthTilePlacement (exists_placements)
open WPNativeQuadraticPullback (upperExpression)
open scoped UpperHalfPlane MatrixGroups Topology

/-- The sewn length lift retains the actual piece comparison and both
placements. In particular its downstairs map intertwines the seam
reflections on each pant separately, for arbitrary target pant points. -/
theorem exists_reflecting_length_lift (l m : Lengths) (t : Triple)
    (hl : ∀ i, l.val i ≤ 3.51) (hm : ∀ i, m.val i ≤ 3.51) :
    let K := thetaHexagon l
    let J := thetaHexagon m
    let u := fun i => period J i / period K i * t i
    letI := ThinPartAmbientCharts.action (pieceCover K t).G
    ∃ (L : Piece K ≃ₜ Piece J) (hSeam : ∀ x, L x ∈ seamSet J ↔ x ∈ seamSet K)
      (F : Double K t ≃ₜ Double J u) (U : ℍ ≃ₜ ℍ) (k : ℝ) (A : Set ℍ)
      (a b : Bool × Bool → SL(2, ℝ)),
      (∀ j x, F (incl K t j x) = incl J u j (doubleHomeomorph L hSeam x)) ∧
      (∀ j x, F (incl K t j (seamReflection K x)) =
        incl J u j (seamReflection J (doubleHomeomorph L hSeam x))) ∧
      (∀ z, (pieceCover J u).pr (U z) = F ((pieceCover K t).pr z)) ∧
      (∀ j (x : Piece K), (pieceCover K t).pr (motion a j x.val) = pieceMap K t j x) ∧
      (∀ j (x : Piece K), U (motion a j x.val) = motion b j (L x).val) ∧
      (∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s) ∧
      0 < k ∧ k < 1 ∧ IsCompact A ∧
      IsFundamentalDomain (pieceCover K t).G A (volume : Measure ℍ) ∧
      EnergyOn k (lengthSum (ofLen l.val l.property hl) (ofLen m.val m.property hm)) U A := by
  classical
  let K := thetaHexagon l
  let J := thetaHexagon m
  let u := fun i => period J i / period K i * t i
  let H := ofLen l.val l.property hl
  let H' := ofLen m.val m.property hm
  letI := ThinPartAmbientCharts.action (pieceCover K t).G
  have hK (i : Fin 3) : K.length (cuffIndex i) = H.a i :=
    HyperbolicPants.Lengths.hexagon_length l.val l.property i
  have hJ (i : Fin 3) : J.length (cuffIndex i) = H'.a i :=
    HyperbolicPants.Lengths.hexagon_length m.val m.property i
  obtain ⟨k, C, C', hk, hk', hmap⟩ := exists_length_map_on_tiles H H'
  obtain ⟨L, hSide, hSeam, hDist, hLip, hLip', hTile⟩ := hmap K J hK hJ
    (thetaHexagon_orientation l) (thetaHexagon_orientation m)
  obtain ⟨F, hF⟩ := LengthMapSewing.exists_sewn_homeomorph L hSeam
    (LengthMapSewing.half_apply L hSide hDist) t
  have hFpiece (i : Bool × Bool) (p : Piece K) :
      F (pieceMap K t i p) = pieceMap J u i (L p) := by
    rcases i with ⟨j, c⟩
    cases c
    · simpa only [pieceMap, Function.comp_apply, pieceInclusion, doubleHomeomorph_left] using
        hF j (left K p)
    · simpa only [pieceMap, Function.comp_apply, pieceInclusion, doubleHomeomorph_right] using
        hF j (right K p)
  obtain ⟨a, ha⟩ := exists_placements K t
  obtain ⟨b, hb⟩ := exists_placements J u
  obtain ⟨U, d, hU, hMap⟩ :=
    LengthMapLift.exists_lift_on_pieces l m t u F L hFpiece (motion a) (motion b) ha hb
  have hLift := LengthSurfaceEnergy.lift_projection l m t u F U hU
  have hRegular := LengthSurfaceEnergy.locally_lipschitz_of_piece_lift l m t u F L U a b d
    hLip hLip' hFpiece ha hb hMap hLift
  have hRead (i : Bool × Bool) (x : Piece K) : U (motion a i x.val) =
      nativeSL2 (d i * b i) (pieceOrientation i.2 (L x).val) := by
    simpa only [motion, IsometryEquiv.mul_apply, nativeSL2.map_mul] using hMap i x
  have hEnergy (i : Bool × Bool) : EnergyOn k (1 / 4 * lengthSum H H') U (tile K a i) :=
    hTile i.2 (a i) (d i * b i) U (hRead i)
  have hCompact (i : Bool × Bool) : IsCompact (tile K a i) :=
    (HyperbolicPants.Topology.region_compact K).image (motion a i).continuous
  have hSum := EnergyOn.iUnion (fun i => (hCompact i).isClosed.measurableSet)
    (tiles_aedisjoint (t := t) ha) hEnergy
  have hQuarter : (Fintype.card (Bool × Bool) : ℝ) * (1 / 4 * lengthSum H H') =
      lengthSum H H' := by
    norm_num [Fintype.card_prod, Fintype.card_bool] <;> ring
  have hTotal : EnergyOn k (lengthSum H H') U (⋃ i, tile K a i) := by
    rw [hQuarter] at hSum
    exact hSum
  refine ⟨L, hSeam, F, U, k, ⋃ i, tile K a i, a, fun i => d i * b i, hF, ?_,
    hU, ha, hRead, hRegular, hk, hk', isCompact_iUnion hCompact, tiles_fundamental ha, hTotal⟩
  intro j p
  rw [hF, LengthMapReflection.double_commutes]

/-- The motion from one developed hexagon to its seam-reflected
partner in the same pant. -/
def sheetReflection (a : Bool × Bool → SL(2, ℝ)) (i : Bool × Bool) : ℍ ≃ᵢ ℍ :=
  (motion a i).symm.trans (motion a (i.1, !i.2))

/-- On the source tile the two plane reflections intertwine the same
lift. The target motion is determined by the target pant's other
hexagon and uses no target collar. -/
theorem lift_commutes_with_sheetReflection
    {K J : HyperbolicPolygons.Hexagon.RightAngledHexagon}
    (L : Piece K ≃ₜ Piece J) (U : ℍ ≃ₜ ℍ) (a b : Bool × Bool → SL(2, ℝ))
    (h : ∀ j (x : Piece K), U (motion a j x.val) = motion b j (L x).val)
    (j : Bool × Bool) (x : Piece K) :
    U (sheetReflection a j (motion a j x.val)) =
      sheetReflection b j (U (motion a j x.val)) := by
  rw [h j x]
  change U (motion a (j.1, !j.2) ((motion a j).symm (motion a j x.val))) =
    motion b (j.1, !j.2) ((motion b j).symm (motion b j (L x).val))
  rw [IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply, h]

/-- In the source quotient the plane motion reads out as the whole
pant seam reflection on the same bank. -/
theorem source_sheetReflection_projection
    (K : HyperbolicPolygons.Hexagon.RightAngledHexagon) (t : Triple)
    (a : Bool × Bool → SL(2, ℝ))
    (h : ∀ j (x : Piece K), (pieceCover K t).pr (motion a j x.val) = pieceMap K t j x)
    (j : Bool × Bool) (x : Piece K) :
    (pieceCover K t).pr (sheetReflection a j (motion a j x.val)) =
      incl K t j.1 (seamReflection K (pieceInclusion K j.2 x)) := by
  change (pieceCover K t).pr (motion a (j.1, !j.2) ((motion a j).symm (motion a j x.val))) = _
  rw [IsometryEquiv.symm_apply_apply, h, seamReflection_incl]
  rfl

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLengthWitness

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLengthWitness.exists_reflecting_length_lift

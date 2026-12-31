/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
import Bolza.ThetaFamily.Dumbbell.RealizeCuffArcs
import Bolza.PaperSkeleton.BolzaFN.Point

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutCongruence

open Set Model Theta
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Uniqueness (hexagon_unique)
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.ActualHexagons (ChamberHexagon)
open MetricPants.ActualSideGluingMotion (pieceMotion mem_side_transport)
open MetricPants.SeamComplementCover (BaseCut)
open MetricPants.CutSideHomeomorph (forgetCut)
open MetricPants.LiftedSides (piece)
open MetricPants.SignedCuffPeriodCut (boundaryAt)
open MetricPants.SeamChamberOrbits (chamber)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeCuffArcs (arc_half_period cutMap_cuff_half)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.PantsCongruence (liftPiece liftPiece_incl sheet)
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- A motion from the equilateral model into the first developed hexagon. -/
theorem exists_labelled_motion (P : CutPants cut)
    (hL : ∀ i, l.val i = WPLeaf.bolzaLength) :
    ∃ m : ℍ ≃ᵢ ℍ, ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j := by
  have h (i : Fin 3) : (K).length (cuffIndex i) = P.G₀.hexagon.length (cuffIndex i) := by
    change (HyperbolicPants.Lengths.hexagon BolzaFN.lengths.val BolzaFN.lengths.property).length
      (cuffIndex i) = _
    rw [HyperbolicPants.Lengths.hexagon_length, P.length₀, hL,
      (BolzaFN.lengths_eq i).trans BolzaFN.length_eq.symm]
  exact hexagon_unique K P.G₀.hexagon (h 0) (h 1) (h 2)

private theorem seam_transport (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (q : Piece K) :
    pieceMotion K P.G₀.hexagon m hm q ∈ seamSet P.G₀.hexagon ↔ q ∈ seamSet K := by
  change m q.val ∈ seams P.G₀.hexagon ↔ q.val ∈ seams K
  simp only [seams, mem_iUnion, mem_side_transport K P.G₀.hexagon m hm]

/-- The labelled pants placement into the fixed cut preserves the two hexagon labels. -/
def placement (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : Pants K ≃ₜ BaseCut D b cut.z :=
  (liftPiece (pieceMotion K P.G₀.hexagon m hm) (seam_transport P m hm) false).toHomeomorph.trans
    P.equiv

theorem placement_piece (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (c : Bool) (q : Piece K) :
    placement P m hm (pieceInclusion K c q) =
      P.equiv (pieceInclusion P.G₀.hexagon c (pieceMotion K P.G₀.hexagon m hm q)) := by
  change P.equiv (liftPiece (pieceMotion K P.G₀.hexagon m hm) (seam_transport P m hm) false
    (pieceInclusion K c q)) = _
  rw [liftPiece_incl]
  rfl

/-- The projection of the placed cut on either hexagon is a single native
isometric development. The two hexagons retain their common seam placement. -/
theorem placement_projection (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (c : Bool) (q : Piece K) :
    forgetCut X.val (piece X.val (D.side b) cut.z)
      (placement P m hm (pieceInclusion K c q)) =
      X.val.projection ((if c then P.motion.symm else 1) (m q.val)) := by
  rw [placement_piece]
  let H := P.G₀.hexagon
  let p := pieceMotion K H m hm q
  cases c
  · change forgetCut X.val _ (P.equiv (left H p)) = X.val.projection p.val
    rw [P.on_left] <;> rfl
  · let J := P.G₁.hexagon
    let T := pieceMotion J H P.motion P.vertices
    obtain ⟨v, hv⟩ := T.surjective p
    change forgetCut X.val _ (P.equiv (right H p)) = X.val.projection (P.motion.symm p.val)
    rw [← hv, P.on_right v]
    change X.val.projection v.val = X.val.projection (P.motion.symm (P.motion v.val))
    rw [IsometryEquiv.symm_apply_apply]

private theorem half_from_start (i : Fin 3) (u : unitInterval) :
    dist (half K i u).val ((K).vertex (cuffIndex i)) = (K).length (cuffIndex i) * u.val := by
  change dist (half K i u) (start K i) = _
  have h := half_dist K i u 0
  have hZero : ((0 : unitInterval) : ℝ) = 0 := rfl
  simpa only [(half K i).source, hZero, sub_zero, abs_of_nonneg u.property.1] using h

/-- On each cuff half the placed model angle has the signed bank origin and unit speed. -/
theorem placement_half (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (c : Bool) (u : unitInterval) :
    placement P m hm (pieceInclusion K c (half K i u)) =
      boundaryAt (cut.T (cut.q i))
        (cut.s i + angularSign (if c then P.side₁ i else P.side₀ i) * (u.val / 2)) := by
  let H := P.G₀.hexagon
  let q := pieceMotion K H m hm (half K i u)
  have hq : q.val ∈ H.side (cuffIndex i) :=
    (mem_side_transport K H m hm _ _).mpr (half_mem_side K i u)
  have hlen : (K).length (cuffIndex i) = H.length (cuffIndex i) := by
    change dist ((K).vertex (cuffIndex i)) ((K).vertex (cuffIndex i + 1)) = _
    symm
    change dist (H.vertex (cuffIndex i)) (H.vertex (cuffIndex i + 1)) = _
    rw [← hm (cuffIndex i), ← hm (cuffIndex i + 1), m.dist_eq]
  have hd : dist q.val (H.vertex (cuffIndex i)) = l.val (cut.q i).val.1 / 2 * u.val := by
    change dist (m (half K i u).val) (H.vertex (cuffIndex i)) = _
    rw [← hm, m.dist_eq, half_from_start i u, hlen, P.length₀]
  rw [placement_piece]
  cases c
  · change P.equiv (left H q) = _
    rw [P.on_left]
    exact cutMap_cuff_half P.G₀ i (arc_half_period P i) u q hq hd
  · let J := P.G₁.hexagon
    let T := pieceMotion J H P.motion P.vertices
    obtain ⟨v, hv⟩ := T.surjective q
    have hf : v.val ∈ J.side (cuffIndex i) := by
      apply (mem_side_transport J H P.motion P.vertices _ _).mp
      change (T v).val ∈ H.side (cuffIndex i)
      rw [hv]
      exact hq
    have he : dist v.val (J.vertex (cuffIndex i)) = l.val (cut.q i).val.1 / 2 * u.val := by
      rw [← P.motion.dist_eq, P.vertices]
      change dist (T v).val (H.vertex (cuffIndex i)) = _
      rw [hv]
      exact hd
    change P.equiv (right H q) = _
    rw [← hv, P.on_right v]
    exact cutMap_cuff_half P.G₁ i (arc_half_period P i) u v hf he

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutCongruence

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutCongruence
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingOpen
import Bolza.ThetaFamily.OrbitSurface.DoublePieces
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces

open Set Topology MeasureTheory Model Theta
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Coordinates (coord form)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.ActualSideGluingMotion (pieceMotion mem_side_transport)
open MetricPants.ActualSideGluingOpen (cutMap_mem_interior)
open MetricPants.CutArcLift (cutInterior)
open MetricPants.CutSideHomeomorph (forgetCut sideView sideView_injective)
open MetricPants.LiftedSides (piece)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (strictCuffs)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.DoublePieces (piece_side_null)
open AC0070ThetaDistortionCutCongruence (placement placement_piece placement_projection)
open scoped UpperHalfPlane

local notation "K" => thetaHexagon BolzaFN.lengths

/-- The open hexagon defined by strict supporting-line inequalities. -/
def openHexagon (H : RightAngledHexagon) : Set ℍ :=
  ⋂ i, {z | form (coord z) (H.line i).outward < 0}

theorem openHexagon_isOpen (H : RightAngledHexagon) : IsOpen (openHexagon H) := by
  apply isOpen_iInter_of_finite
  intro i
  have hd : Continuous (fun z : ℍ => 2 * z.im) :=
    continuous_const.mul UpperHalfPlane.continuous_im
  have hd₀ (z : ℍ) : 2 * z.im ≠ 0 := mul_ne_zero (by norm_num) z.im_ne_zero
  have hnorm := (UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)
  have h₀ : Continuous (fun z : ℍ => z.re / z.im) :=
    UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im (fun z => z.im_ne_zero)
  have h₁ : Continuous (fun z : ℍ => (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)) :=
    (hnorm.sub continuous_const).div hd hd₀
  have h₂ : Continuous (fun z : ℍ => (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)) :=
    (hnorm.add continuous_const).div hd hd₀
  exact isOpen_lt (((h₀.mul continuous_const).add (h₁.mul continuous_const)).sub
    (h₂.mul continuous_const)) continuous_const

theorem openHexagon_subset (H : RightAngledHexagon) : openHexagon H ⊆ region H := by
  intro z hz
  refine mem_iInter.mpr fun i => ?_
  change form (coord z) (H.line i).outward ≤ 0
  have hi : form (coord z) (H.line i).outward < 0 := mem_iInter.mp hz i
  exact hi.le

theorem openHexagon_diff_null (H : RightAngledHexagon) :
    (volume : Measure ℍ) (region H \ openHexagon H) = 0 := by
  apply measure_mono_null (t := ⋃ i, H.side i) _ (piece_side_null (H := H))
  rintro z ⟨hz, hnot⟩
  by_contra hSide
  apply hnot
  refine mem_iInter.mpr fun i => ?_
  change form (coord z) (H.line i).outward < 0
  have hi : form (coord z) (H.line i).outward ≤ 0 := mem_iInter.mp hz i
  refine lt_of_le_of_ne hi ?_
  intro hz₀
  exact hSide (mem_iUnion.mpr ⟨i, (mem_side_iff H i z).mpr ⟨hz, hz₀⟩⟩)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The two isometric developments of the labelled model hexagon. -/
def development (P : CutPants cut) (m : ℍ ≃ᵢ ℍ) (c : Bool) : ℍ ≃ᵢ ℍ :=
  m.trans (if c then P.motion.symm else 1)

theorem projection_development (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (c : Bool) (q : Piece K) :
    forgetCut X.val (piece X.val (D.side b) cut.z)
      (placement P m hm (pieceInclusion K c q)) = X.val.projection (development P m c q.val) :=
  placement_projection P m hm c q

private theorem strictCuffs_transport {H J : RightAngledHexagon} (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m (H.vertex j) = J.vertex j) {q : Piece H} (hq : q ∈ strictCuffs H) :
    pieceMotion H J m hm q ∈ strictCuffs J := by
  intro i
  change form (coord (m q.val)) (J.line (cuffIndex i)).outward < 0
  rw [MetricPants.ActualSideGluingMotion.score_transport H J m hm]
  exact hq i

theorem placed_inside_cut (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (c : Bool) {q : Piece K} (hq : q ∈ strictCuffs K) :
    placement P m hm (pieceInclusion K c q) ∈ cutInterior X.val (piece X.val (D.side b) cut.z) := by
  rw [placement_piece]
  let H := P.G₀.hexagon
  let p := pieceMotion K H m hm q
  have hp : p ∈ strictCuffs H := strictCuffs_transport m hm hq
  cases c
  · change P.equiv (left H p) ∈ _
    rw [P.on_left]
    exact (cutMap_mem_interior P.G₀ cut.hst cut.hts cut.he p).mpr hp
  · let J := P.G₁.hexagon
    let T := pieceMotion J H P.motion P.vertices
    obtain ⟨v, hv⟩ := T.surjective p
    have hv' : v ∈ strictCuffs J := by
      intro i
      rw [← MetricPants.ActualSideGluingMotion.score_transport J H P.motion P.vertices]
      change form (coord (T v).val) (H.line (cuffIndex i)).outward < 0
      rw [hv]
      exact hp i
    change P.equiv (right H p) ∈ _
    rw [← hv, P.on_right v]
    exact (cutMap_mem_interior P.G₁ cut.hst cut.hts cut.he v).mpr hv'

/-- Native projection on the developed open hexagons only identifies points
already identified in the cut pant. -/
theorem developed_projection_eq (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    {c d : Bool} {q r : Piece K} (hq : q ∈ strictCuffs K) (hr : r ∈ strictCuffs K)
    (he : X.val.projection (development P m c q.val) =
      X.val.projection (development P m d r.val)) :
    pieceInclusion K c q = pieceInclusion K d r := by
  let C := cutInterior X.val (piece X.val (D.side b) cut.z)
  let x : C := ⟨_, placed_inside_cut P m hm c hq⟩
  let y : C := ⟨_, placed_inside_cut P m hm d hr⟩
  have hf : sideView X.val x = sideView X.val y := by
    apply Subtype.ext
    change forgetCut X.val _ (placement P m hm (pieceInclusion K c q)) =
      forgetCut X.val _ (placement P m hm (pieceInclusion K d r))
    rw [projection_development, projection_development]
    exact he
  exact (placement P m hm).injective (congrArg Subtype.val (sideView_injective X.val hf))

theorem developed_projection_injOn (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (c : Bool) :
    InjOn X.val.projection (development P m c '' openHexagon K) := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ he
  let q' : Piece K := ⟨q, openHexagon_subset K hq⟩
  let r' : Piece K := ⟨r, openHexagon_subset K hr⟩
  have e := developed_projection_eq P m hm
    (q := q') (r := r') (c := c) (d := c)
    (fun i => mem_iInter.mp hq (cuffIndex i)) (fun i => mem_iInter.mp hr (cuffIndex i)) he
  have eq := (ThetaFamily.DoubleAtlasBall.pieceInclusion_isometry K c).injective e
  exact congrArg (fun p : Piece K => development P m c p.val) eq

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces.openHexagon_subset
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces.openHexagon_diff_null

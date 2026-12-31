/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutPantsReflection
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionMotionContinuation
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingAlign
import Bolza.HyperbolicPolygons.AreaComplete

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamContinuation

open Set Filter Topology MeasureTheory Model Theta
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open HyperbolicPolygons.Coordinates (coord form)
open HyperbolicPants.Gluing
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.ActualSideGluingAlign (seamAlign seam_motion_dichotomy)
open MetricPants.ActualSideGluingEdges (closedPoint)
open MetricPants.ActualSideGluingMotion (pieceMotion)
open MetricPants.CutArcLift (projects_into_interior_iff)
open MetricPants.CutSideHomeomorph (forgetCut)
open MetricPants.LiftedSides (piece piece_mem_projects)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs piece_mem_pantsOpen)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Reflection (reflect)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection_incl)
open AC0070ThetaDistortionCutArea (projectPant)
open AC0070ThetaDistortionCutCongruence (placement_piece)
open AC0070ThetaDistortionPlacedPieces
open AC0070ThetaDistortionCutPantsReflection
open AC0070ThetaDistortionMotionContinuation (continue_projected_motion)
open scoped UpperHalfPlane ENNReal

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem openHexagon_nonempty (H : RightAngledHexagon) : (openHexagon H).Nonempty := by
  by_contra h
  have ha := openHexagon_diff_null H
  rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty] at ha
  have hπ := HyperbolicPolygons.AreaComplete.hexagon_area_eq_pi H
  rw [ha, ENNReal.toReal_zero] at hπ
  exact Real.pi_ne_zero hπ.symm

/-- Align the two labelled hexagons across the selected physical seam.
The identity alternative would identify distinct points of the open pant. -/
theorem seamAlign_reflects_cut (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (i : Fin 3) :
    ((seamAlign P.G₀ P.G₁ i).val : ℍ ≃ᵢ ℍ) * P.motion.symm =
      reflect (P.G₀.hexagon.line (seamIndex i)) := by
  let d : X.val.group := (seamAlign P.G₀ P.G₁ i).val
  rcases seam_motion_dichotomy P.G₀ P.G₁ P.motion P.vertices i with h | h
  · change (d : ℍ ≃ᵢ ℍ) * P.motion.symm = 1 at h
    obtain ⟨q, hq⟩ := openHexagon_nonempty K
    let p : Piece K := ⟨q, openHexagon_subset K hq⟩
    have hp : ∀ j, form (coord p.val) ((K).line j).outward < 0 := mem_iInter.mp hq
    have he := congrArg (fun M : ℍ ≃ᵢ ℍ => M (m q)) h
    change (d : ℍ ≃ᵢ ℍ) (P.motion.symm (m q)) = m q at he
    have hProj : X.val.projection (development P m false p.val) =
        X.val.projection (development P m true p.val) := by
      change X.val.projection (m q) = X.val.projection (P.motion.symm (m q))
      exact (congrArg X.val.projection he.symm).trans
        (projection_invariant X.val d (P.motion.symm (m q)))
    have hEq := developed_projection_eq P m hm (c := false) (d := true) (q := p) (r := p)
      (fun j => hp (cuffIndex j)) (fun j => hp (cuffIndex j)) hProj
    have hs := ((left_eq_right_iff K p p).mp hEq).2
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show p.val ∈ seams K from hs)
    exact False.elim ((hp (seamIndex j)).ne ((K).side_subset_line _ hj))
  · exact h

/-- The inclusion of the first developed open hexagon takes values in the
interior of the fixed cut lift. -/
theorem first_openHexagon_subset_piece (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) :
    m '' openHexagon K ⊆ piece X.val (D.side b) cut.z := by
  rintro _ ⟨q, hq, rfl⟩
  let p : Piece K := ⟨q, openHexagon_subset K hq⟩
  have h := placed_inside_cut P m hm false (q := p) (fun j => mem_iInter.mp hq (cuffIndex j))
  rw [placement_piece] at h
  let p' := pieceMotion K P.G₀.hexagon m hm p
  change P.equiv (left P.G₀.hexagon p') ∈ _ at h
  rw [P.on_left] at h
  exact (projects_into_interior_iff X.val _ (closedPoint P.u₀.val P.G₀ p')).mp h

private def extendSideReflection (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : X.val.carrier → X.val.carrier :=
  Function.extend (Subtype.val : D.side b → X.val.carrier)
    (Subtype.val ∘ sideReflection P m hm) id

private theorem extendSideReflection_apply (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (x : D.side b) :
    extendSideReflection P m hm x.val = (sideReflection P m hm x).val :=
  Subtype.val_injective.extend_apply _ _ x

private theorem seam_seed (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (i : Fin 3) :
    EqOn (extendSideReflection P m hm ∘ X.val.projection)
      (X.val.projection ∘ reflect (P.G₀.hexagon.line (seamIndex i))) (m '' openHexagon K) := by
  rintro _ ⟨q, hq, rfl⟩
  let p : Piece K := ⟨q, openHexagon_subset K hq⟩
  have hCuff : left K p ∈ (pantsCuffs K)ᶜ :=
    (piece_mem_pantsOpen K false p).mpr (fun j => mem_iInter.mp hq (cuffIndex j))
  let x := openPlacement P m hm ⟨left K p, hCuff⟩
  have hx : x.val = X.val.projection (m q) := by
    rw [show x.val = projectPant P m hm (left K p) from openPlacement_val P m hm _]
    exact projection_development P m hm false p
  change extendSideReflection P m hm (X.val.projection (m q)) = _
  rw [← hx, extendSideReflection_apply, show x = openPlacement P m hm ⟨left K p, hCuff⟩ from rfl,
    sideReflection_openPlacement]
  change projectPant P m hm (ThetaFamily.Symmetry.PantsCongruence.seamReflection K
    (pieceInclusion K false p)) = _
  rw [seamReflection_incl]
  change forgetCut X.val _ (AC0070ThetaDistortionCutCongruence.placement P m hm
    (pieceInclusion K true p)) = _
  rw [projection_development]
  let d : X.val.group := (seamAlign P.G₀ P.G₁ i).val
  have hs := congrArg (fun A : ℍ ≃ᵢ ℍ => A (m q)) (seamAlign_reflects_cut P m hm i)
  change (d : ℍ ≃ᵢ ℍ) (P.motion.symm (m q)) =
    reflect (P.G₀.hexagon.line (seamIndex i)) (m q) at hs
  change X.val.projection (P.motion.symm (m q)) =
    X.val.projection (reflect (P.G₀.hexagon.line (seamIndex i)) (m q))
  exact (projection_invariant X.val d (P.motion.symm (m q))).symm.trans
    (congrArg X.val.projection hs)

/-- Reflection of the full native cut lift in any of its developed seams
projects to the seam reflection of the model pant. -/
theorem sideReflection_eq_developed_seam (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (i : Fin 3)
    {z : ℍ} (hz : z ∈ piece X.val (D.side b) cut.z) :
    (sideReflection P m hm ⟨X.val.projection z, piece_mem_projects hz⟩).val =
      X.val.projection (reflect (P.G₀.hexagon.line (seamIndex i)) z) := by
  let F := extendSideReflection P m hm ∘ X.val.projection
  have hLoc (x : ℍ) (hx : x ∈ piece X.val (D.side b) cut.z) :
      ∃ A : ℍ ≃ᵢ ℍ, F =ᶠ[𝓝 x] X.val.projection ∘ A := by
    obtain ⟨A, hA⟩ := sideReflection_native_germ P m hm x (piece_mem_projects hx)
    refine ⟨A, hA.mono fun w ⟨hw, he⟩ => ?_⟩
    change extendSideReflection P m hm (X.val.projection w) = _
    rw [extendSideReflection_apply P m hm ⟨X.val.projection w, hw⟩]
    exact he
  obtain ⟨q, hq⟩ := openHexagon_nonempty K
  have hOpen := m.toHomeomorph.isOpenMap _ (openHexagon_isOpen K)
  have hq' : m q ∈ m '' openHexagon K := mem_image_of_mem _ hq
  have hNear : ∀ᶠ x in 𝓝 (m q), x ∈ m '' openHexagon K := hOpen.mem_nhds hq'
  have hSeed := hNear.mono fun x hx => seam_seed P m hm i hx
  have hEq := continue_projected_motion X.val isPreconnected_connectedComponentIn _
    hLoc (first_openHexagon_subset_piece P m hm hq') hSeed hz
  change extendSideReflection P m hm (X.val.projection z) = _ at hEq
  rwa [extendSideReflection_apply P m hm ⟨X.val.projection z, piece_mem_projects hz⟩] at hEq

#print axioms sideReflection_eq_developed_seam

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamContinuation

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAreaRestriction
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAngle
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativeTransition

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutPantsReflection

open Set Filter Topology Model Theta
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open HyperbolicPants.Topology (region_compact)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutArcLift (cutInterior)
open MetricPants.CutCollarLift (signedBoundary_outside)
open MetricPants.CutSideHomeomorph (sideHomeomorph sideHomeomorph_apply)
open MetricPants.LiftedSides (piece piece_mem_projects)
open MetricPants.SignedCuffPeriodCut (boundaryAt_mem)
open ThetaFamily.CuffCircle (period cuffParam)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs piece_mem_pantsOpen)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection seamReflection_incl)
open AC0070ThetaDistortionCutAngle (placement_cuffParam)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionPlacedPieces (development projection_development placed_inside_cut)
open AC0070ThetaDistortionCutArea (projectPant)
open AC0070ThetaDistortionCutAreaRestriction (openCutPant)
open AC0070ThetaDistortionNativeTransition (native_transition_germ)
open scoped UpperHalfPlane

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem hasPiece (x : Pants K) : ∃ c p, pieceInclusion K c p = x := by
  have h : x ∈ range (left K) ∪ range (right K) := by
    rw [range_left_union_right]
    exact mem_univ _
  rcases h with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨false, p, hp⟩
  · exact ⟨true, p, hp⟩

/-- The placement identifies the model pant minus its cuffs with the interior
of the labelled native cut. -/
theorem pantsOpen_iff_openCutPant (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (x : Pants K) :
    x ∈ (pantsCuffs K)ᶜ ↔ x ∈ openCutPant P m hm := by
  constructor
  · intro hx
    obtain ⟨c, p, rfl⟩ := hasPiece x
    exact placed_inside_cut P m hm c ((piece_mem_pantsOpen K c p).mp hx)
  · intro hx hCuff
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hCuff
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective s
    change placement P m hm (cuffParam K i (a : AddCircle (period K i))) ∈
      cutInterior X.val (piece X.val (D.side b) cut.z) at hx
    rw [placement_cuffParam] at hx
    exact signedBoundary_outside cut.hz (cut.q i) (boundaryAt_mem _ _) hx

theorem seamReflection_open (x : Pants K) :
    x ∈ (pantsCuffs K)ᶜ ↔ seamReflection K x ∈ (pantsCuffs K)ᶜ := by
  obtain ⟨c, p, rfl⟩ := hasPiece x
  rw [seamReflection_incl, piece_mem_pantsOpen, piece_mem_pantsOpen]

/-- The marked open pant in its fixed native side. -/
def openPlacement (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : ↥((pantsCuffs K)ᶜ) ≃ₜ D.side b :=
  ((placement P m hm).subtype (pantsOpen_iff_openCutPant P m hm)).trans
    (sideHomeomorph X.val cut.hz (D.openSide b) (D.connectedSide b))

theorem openPlacement_val (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (x : ↥((pantsCuffs K)ᶜ)) :
    (openPlacement P m hm x).val = projectPant P m hm x.val :=
  sideHomeomorph_apply X.val cut.hz (D.openSide b) (D.connectedSide b) _

/-- Seam reflection transported to the native open side of the fixed cut. -/
def sideReflection (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : D.side b ≃ₜ D.side b :=
  (openPlacement P m hm).symm.trans
    (((seamReflection K).toHomeomorph.subtype seamReflection_open).trans (openPlacement P m hm))

theorem sideReflection_openPlacement (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (x : ↥((pantsCuffs K)ᶜ)) :
    (sideReflection P m hm (openPlacement P m hm x)).val =
      projectPant P m hm (seamReflection K x.val) := by
  change (openPlacement P m hm (((seamReflection K).toHomeomorph.subtype seamReflection_open)
    ((openPlacement P m hm).symm (openPlacement P m hm x)))).val = _
  rw [Homeomorph.symm_apply_apply, openPlacement_val]
  rfl

/-- On the whole open side, including points on a seam, the transported pant
reflection is given locally by one ambient isometry of the native cover. -/
theorem sideReflection_native_germ (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (z : ℍ) (hz : X.val.projection z ∈ D.side b) :
    ∃ A : ℍ ≃ᵢ ℍ, ∀ᶠ w in 𝓝 z, ∃ hw : X.val.projection w ∈ D.side b,
      (sideReflection P m hm ⟨X.val.projection w, hw⟩).val = X.val.projection (A w) := by
  apply native_transition_germ X.val X.val (D.openSide b) (D.openSide b) (sideReflection P m hm)
    (fun _ : Bool => region K) (fun _ => region_compact K)
    (development P m) (fun c => development P m (!c)) _ z hz
  intro x
  obtain ⟨y, hy⟩ := (openPlacement P m hm).surjective x
  obtain ⟨c, p, hp⟩ := hasPiece y.val
  refine ⟨c, p.val, p.property, ?_, ?_⟩
  · rw [← projection_development P m hm c p, hp, ← hy]
    exact (openPlacement_val P m hm y).symm
  · rw [← projection_development P m hm (!c) p, ← seamReflection_incl, hp, ← hy]
    exact (sideReflection_openPlacement P m hm y).symm

#print axioms pantsOpen_iff_openCutPant
#print axioms sideReflection_native_germ

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutPantsReflection

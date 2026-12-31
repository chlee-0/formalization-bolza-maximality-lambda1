/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesNativeMarkedReturn
import all Bolza.G4TorusSidesNativeMarkedReturn
import Bolza.G4AmbientJointDiskRetainedMarks
import Bolza.G4TorusSidesPositiveMinimum
import Bolza.G4TorusSidesCyclicInnermost
import Bolza.G4AmbientBridgeNativeTrace
import all Bolza.G4AmbientBridgeAvoidance
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Bolza.PaperSkeleton.Straightening.SimpleGeodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskMinimumReturn

open Set Topology TauCeti PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.Straightening.CrosscutLift (injective_equivariant_lift)
open PaperSkeleton.Straightening.Carriers (axisLift_injective)
open PaperSkeleton.Straightening.SimpleGeodesics (simpleGeodesic_class simpleGeodesic_axis_injective)
open PaperSkeleton.Straightening.Simplicity (projected_axis_periodic)
open PaperSkeleton.MetricPants.FermiStrips (chart chart_axis)
open G4AmbientBridgeCylinder G4AmbientBridgeLift
open G4AmbientBridgeAvoidance (range_projection)
open G4AmbientJointDiskRetainedMarks (exists_retained_mark_window)
open G4TorusSidesContactMinimum G4TorusSidesPositiveMinimum
open G4TorusSidesNativeMarkedReturn (axis_range_projects_to_cuff period_injective_of_native_path)
open G4TorusSidesReturnRegion G4TorusSidesCyclicInnermost
open G4TorusSidesUniversalReturn (planeDevelopment)
open G4TorusSidesMinimumReturnTube G4TorusSidesDevelopedProjection G4TorusSidesDevelopedLiftFamily
open scoped UpperHalfPlane

/-- Keep the two proper full lifts from the checked minimum-return
construction, so the two bank identities apply to the same lifts
in the projected jointly marked disk theorem. -/
theorem exists_retained_return_at_positive_minimum {X : Surface} {x : X.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) (hn : (range p ∩ range ξ.path).Nonempty) :
    ∃ (e : ℍ ≃ₜ ℂ) (L M : X.group → C(ℝ, ℂ)) (E : ReturnRegion L M) (U : Set ℂ),
      let f := nativeProjection X e
      (∀ j, Function.Injective (L j)) ∧ (∀ j, Function.Injective (M j)) ∧
      (∀ K : Set ℂ, IsCompact K → IsCompact (L E.i ⁻¹' K)) ∧
      (∀ K : Set ℂ, IsCompact K → IsCompact (M E.j ⁻¹' K)) ∧
      IsOpen U ∧ E.region ⊆ U ∧ InjOn f U ∧
      (∀ z ∈ U, f z ∈ range p ↔ z ∈ range (L E.i)) ∧
      (∀ z ∈ U, f z ∈ range ξ.path ↔ z ∈ range (M E.j)) ∧
      f ⁻¹' range p ∩ E.region = L E.i '' uIcc E.s E.t ∧
      f ⁻¹' range ξ.path ∩ E.region = M E.j '' uIcc E.u E.v := by
  obtain ⟨g, hg, _, hξ, hlen⟩ := simpleGeodesic_class X ξ
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨G, _, Q, hpr, hG, hproj, hQi, hQe, hQr⟩ :=
    G4AmbientBridgeNativeTrace.exists_native_loop a p
      (represents_of_freeHomotopic X g ξ.path p hξ hh.symm) hp
  obtain ⟨k, s, t, hst, hs, ht, _, hgap⟩ :=
    exists_cyclic_return_at_positive_minimum a hg ξ hξ hlen p hp hfin hmin hn
      G hpr hG Q hproj hQi hQe hQr
  let H : C(ℝ, ℍ) := ⟨axisLift a, by
    rw [show axisLift a = (fun r => chart a (0, r)) from funext fun r => (chart_axis a r).symm]
    exact (chart a).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hiG := injective_equivariant_lift p hp hg.1 G hpr hG
  have hiH : Function.Injective H := axisLift_injective a
  have hpiG := period_injective_of_native_path p hp G hpr
  have hpiH : InjOn (X.projection ∘ H) (Ico (0 : ℝ) 1) := simpleGeodesic_axis_injective ξ a hξ hlen
  have hGr := range_projection p G hpr hG
  have hHr : range (X.projection ∘ H) = range ξ.path := axis_range_projects_to_cuff a ξ hξ hlen
  have hfin' : (range (X.projection ∘ G) ∩ range (X.projection ∘ H)).Finite := by rwa [hGr, hHr]
  obtain ⟨E, hE⟩ := exists_innermost_of_cyclic_return a G H hiG hiH hG (axisLift_add_one a)
    hpiG hpiH hfin' k hst (hQr.symm.subset hs) (hQr.symm.subset ht)
    (fun w hw he => hgap w hw (hQr.subset he))
  let e := planeDevelopment a
  let f := nativeProjection X e
  let L := developedLift (X := X) e G
  let M := developedLift (X := X) e H
  have hiL (j : X.group) : Function.Injective (L j) :=
    e.injective.comp ((j : ℍ ≃ᵢ ℍ).injective.comp hiG)
  have hiM (j : X.group) : Function.Injective (M j) :=
    e.injective.comp ((j : ℍ ≃ᵢ ℍ).injective.comp hiH)
  have hpG : Function.Periodic (X.projection ∘ G) 1 := by
    intro r
    change X.projection (G (r + 1)) = X.projection (G r)
    rw [hG, projection_invariant]
  have hpH : Function.Periodic (X.projection ∘ H) 1 := projected_axis_periodic a
  have heL : f ∘ L E.i = X.projection ∘ G := nativeProjection_developedLift e G E.i
  have heM : f ∘ M E.j = X.projection ∘ H := nativeProjection_developedLift e H E.j
  have hperL : Function.Periodic (f ∘ L E.i) 1 := by rwa [heL]
  have hperM : Function.Periodic (f ∘ M E.j) 1 := by rwa [heM]
  have hperiodL : InjOn (f ∘ L E.i) (Ico (0 : ℝ) 1) := by rwa [heL]
  have hperiodM : InjOn (f ∘ M E.j) (Ico (0 : ℝ) 1) := by rwa [heM]
  have hL := (congrArg range heL).trans hGr
  have hM := (congrArg range heM).trans hHr
  have hfull : f ⁻¹' (range p ∪ range ξ.path) ∩ E.region = E.rim := by
    rw [hGr, hHr] at hE
    exact hE
  have hf := nativeProjection_continuous X e
  obtain ⟨U, hU, hEU, hiU, hP, hK, _⟩ :=
    minimum_return_has_injective_tube p ξ hp hh hfin hmin hn E hiL hiM
      hf (nativeProjection_open X e) (nativeProjection_local X e) hL hM
      hperL hperM hperiodL hperiodM hfull
  obtain ⟨V, hV, hEV, hVU, hVmark⟩ := exists_retained_mark_window hf (L E.i)
    (isCompact_range p.continuous).isClosed hL hperL hperiodL
    hU hEU hiU (hP.subset.trans (image_subset_range _ _))
  obtain ⟨W, hW, hEW, hWV, hWmark⟩ := exists_retained_mark_window hf (M E.j)
    (isCompact_range ξ.path.continuous).isClosed hM hperM hperiodM
    hV hEV (hiU.mono hVU) (hK.subset.trans (image_subset_range _ _))
  exact ⟨e, L, M, E, W, hiL, hiM, isCompact_preimage_developedLift a e G hG E.i,
    isCompact_preimage_developedLift a e H (axisLift_add_one a) E.j,
    hW, hEW, hiU.mono (hWV.trans hVU), fun z hz => hVmark z (hWV hz), hWmark, hP, hK⟩

end Bolza.G4AmbientJointDiskMinimumReturn

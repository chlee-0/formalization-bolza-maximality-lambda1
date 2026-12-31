/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesMinimumReturnTube
public import Bolza.G4TorusSidesDevelopedProjection
public import Bolza.G4TorusSidesPlanarThickening
import Bolza.G4TorusSidesCyclicInnermost
import Bolza.G4TorusSidesPositiveMinimum
import all Bolza.G4AmbientBridgeAvoidance
import Bolza.G4AmbientBridgeNativeTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNativeMarkedReturn

open Set Topology TauCeti PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.Straightening.CrosscutLift (injective_equivariant_lift)
open PaperSkeleton.Straightening.Carriers (axisLift_injective)
open PaperSkeleton.Straightening.SimpleGeodesics (simpleGeodesic_class simpleGeodesic_axis_injective)
open PaperSkeleton.Straightening.Simplicity (projected_axis_periodic)
open PaperSkeleton.MetricPants.FermiStrips (chart chart_axis)
open G4AmbientBridgeCylinder G4AmbientBridgeLift
open G4AmbientBridgeAvoidance (range_projection)
open G4TorusSidesReturnRegion G4TorusSidesReturnSpan
open G4TorusSidesContactMinimum G4TorusSidesPositiveMinimum
open G4TorusSidesUniversalReturn G4TorusSidesCyclicInnermost
open G4TorusSidesMinimumReturnTube G4TorusSidesDevelopedProjection G4TorusSidesDevelopedLiftFamily
open G4TorusSidesPlanarThickening (exists_thickened_jordan_disk)
open scoped UpperHalfPlane

private theorem axis_range_projects_to_cuff {X : Surface} {g : X.group}
    (a : AxisData X g) (ξ : SimpleGeodesic X) (hξ : Represents X g ξ.path)
    (hlen : ξ.length = translationLength X g) :
    range (X.projection ∘ axisLift a) = range ξ.path := by
  rw [← projected_core ξ a hξ hlen]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    refine ⟨(0, (t : UnitAddCircle)), ⟨rfl, mem_univ _⟩, ?_⟩
    rw [← cylinderPoint_axis a t, cylinderProjection_point] <;> rfl
  · rintro _ ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
    have hr' : r = 0 := hr
    subst r
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨t, ?_⟩
    rw [← cylinderPoint_axis a t, cylinderProjection_point] <;> rfl

private theorem period_injective_of_native_path {X : Surface} {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (G : ℝ → ℍ)
    (hpr : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t) :
    InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1) := by
  intro s hs t ht he
  let u : unitInterval := ⟨s, hs.1, hs.2.le⟩
  let v : unitInterval := ⟨t, ht.1, ht.2.le⟩
  have huv : u = v := hp hs.2 ht.2 ((hpr u).symm.trans (he.trans (hpr v)))
  exact congrArg Subtype.val huv

/-- A positive finite minimum gives a two-bank Jordan region with
exact native marks and distinct corners, inside a larger Jordan
disk that still projects injectively. -/
theorem exists_native_marked_return_at_minimum {X : Surface} {x : X.carrier} (p : Path x x)
    (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) (hn : (range p ∩ range ξ.path).Nonempty) :
    ∃ (e : ℍ ≃ₜ ℂ) (A U : Set ℂ) (a b : ℂ) (q r : Path a b),
      let f := nativeProjection X e
      IsOpen U ∧ A ⊆ U ∧ InjOn f U ∧
      Function.Injective q ∧ Function.Injective r ∧ range q ∩ range r = {a, b} ∧
      IsJordanCurve (range q ∪ range r) ∧ A = filledHull (range q ∪ range r) ∧
      f ⁻¹' range p ∩ A = range q ∧ f ⁻¹' range ξ.path ∩ A = range r ∧ f a ≠ f b ∧
      ∃ J : Set ℂ, IsJordanCurve J ∧ A ⊆ interior (filledHull J) ∧ filledHull J ⊆ U := by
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
  have hG' := injective_equivariant_lift p hp hg.1 G hpr hG
  have hH' : Function.Injective H := axisLift_injective a
  have hpiG := period_injective_of_native_path p hp G hpr
  have hpiH : InjOn (X.projection ∘ H) (Ico (0 : ℝ) 1) := simpleGeodesic_axis_injective ξ a hξ hlen
  have hGr := range_projection p G hpr hG
  have hHr : range (X.projection ∘ H) = range ξ.path := axis_range_projects_to_cuff a ξ hξ hlen
  have hfin' : (range (X.projection ∘ G) ∩ range (X.projection ∘ H)).Finite := by rwa [hGr, hHr]
  obtain ⟨E, hE⟩ := exists_innermost_of_cyclic_return a G H hG' hH' hG (axisLift_add_one a)
    hpiG hpiH hfin' k hst (hQr.symm.subset hs) (hQr.symm.subset ht)
    (fun w hw he => hgap w hw (hQr.subset he))
  let e := planeDevelopment a
  let f := nativeProjection X e
  let L := developedLift (X := X) e G
  let M := developedLift (X := X) e H
  have hiL (j : X.group) : Function.Injective (L j) := e.injective.comp ((j : ℍ ≃ᵢ ℍ).injective.comp hG')
  have hiM (j : X.group) : Function.Injective (M j) := e.injective.comp ((j : ℍ ≃ᵢ ℍ).injective.comp hH')
  have hpG : Function.Periodic (X.projection ∘ G) 1 := by
    intro u
    change X.projection (G (u + 1)) = X.projection (G u)
    rw [hG, projection_invariant]
  have hpH : Function.Periodic (X.projection ∘ H) 1 := projected_axis_periodic a
  have heL : f ∘ L E.i = X.projection ∘ G := nativeProjection_developedLift e G E.i
  have heM : f ∘ M E.j = X.projection ∘ H := nativeProjection_developedLift e H E.j
  have hfull : f ⁻¹' (range p ∪ range ξ.path) ∩ E.region = E.rim := by
    rw [hGr, hHr] at hE
    exact hE
  obtain ⟨U, hU, hAU, hiU, hP, hK, hmarks⟩ :=
    minimum_return_has_injective_tube p ξ hp hh hfin hmin hn E hiL hiM
      (nativeProjection_continuous X e) (nativeProjection_open X e) (nativeProjection_local X e)
      ((congrArg range heL).trans hGr) ((congrArg range heM).trans hHr)
      (heL.symm ▸ hpG) (heM.symm ▸ hpH) (heL.symm ▸ hpiG) (heM.symm ▸ hpiH) hfull
  let q := spanPath (L E.i) E.s E.t
  let r : Path (L E.i E.s) (L E.i E.t) := (spanPath (M E.j) E.u E.v).cast E.start E.finish
  have hq : range q = L E.i '' uIcc E.s E.t := range_spanPath (L E.i) E.s E.t
  have hr : range r = M E.j '' uIcc E.u E.v := range_spanPath (M E.j) E.u E.v
  have hrim : range q ∪ range r = E.rim := by rw [hq, hr] <;> rfl
  have hmeet : range q ∩ range r = {L E.i E.s, L E.i E.t} :=
    (congrArg₂ (fun A B : Set ℂ => A ∩ B) hq hr).trans E.meet
  have huv : E.u ≠ E.v := (E.swap hiL).distinct
  have hiq : Function.Injective q := injective_spanPath (L E.i) (hiL E.i) E.distinct
  have hir : Function.Injective r := injective_spanPath (M E.j) (hiM E.j) huv
  have hlarge := exists_thickened_jordan_disk (E.jordan hiL hiM) hU hAU
  exact ⟨e, E.region, U, L E.i E.s, L E.i E.t, q, r, hU, hAU, hiU, hiq, hir, hmeet,
    hrim.symm ▸ E.jordan hiL hiM, congrArg filledHull hrim.symm,
    hP.trans hq.symm, hK.trans hr.symm, hmarks, hlarge⟩

end Bolza.G4TorusSidesNativeMarkedReturn

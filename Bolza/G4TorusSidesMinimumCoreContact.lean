/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCoreLiftGerm
public import Bolza.G4TorusSidesSelectedLiftGerm
public import Bolza.G4TorusSidesReverseTangency
import Bolza.G4TorusSidesSingletonCoreContact
import Bolza.G4TorusSidesOneSidedSlit

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMinimumCoreContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4AmbientBridgeCylinder G4AmbientBridgeLift
open G4TorusSidesContactMinimum (IsContactMinimum)
open G4TorusSidesCoreLiftGerm (exists_core_germ)
open G4TorusSidesSelectedLiftGerm (exists_selected_lift_germ)
open G4TorusSidesSingletonCoreContact (lies_on_one_side_of_single_core_contact)
open G4TorusSidesOneSidedSlit (one_sided_of_signed_slit)
open G4TorusSidesReverseTangency (no_one_sided_contact_in_fixed_chart)
open scoped UpperHalfPlane

/-- At a finite minimum, a selected lift that meets the core has
at least two distinct core contacts. -/
theorem exists_second_core_contact {X : Surface} {g : X.group}
    (a : AxisData X g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    {x : X.carrier} (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hfinite : (range p ∩ range ξ.path).Finite) (hmin : IsContactMinimum p (range ξ.path))
    (G : C(ℝ, ℍ)) (hpr : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {z : Cylinder} (Q : Path z z) (hQi : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    (hQr : range (cylinderPoint a ∘ G) = range Q)
    {w : Cylinder} (hw : w ∈ range Q) (hw₀ : w.1 = 0) :
    ∃ v ∈ range Q, v.1 = 0 ∧ v ≠ w := by
  by_contra hn
  have hsole : ∀ v ∈ range Q, v.1 = 0 → v = w := by
    intro v hv he
    by_contra hne
    exact hn ⟨v, hv, he, hne⟩
  have hsides := lies_on_one_side_of_single_core_contact Q hQi hw hw₀ hsole
  obtain ⟨U, hU, hwU, hi, hmov⟩ :=
    exists_selected_lift_germ a p hp G hpr hG (hQr.symm.subset hw)
  obtain ⟨V, hV, hVcore, hfix⟩ := exists_core_germ a ξ hξ hlen
  have hwV : w ∈ V := hVcore ⟨hw₀, mem_univ _⟩
  let B : Radial × UnitAddCircle → Cylinder := fun y => (y.1.val, y.2)
  have hRadial : IsOpen Radial := isOpen_Ioo
  have hB : IsOpenEmbedding B :=
    hRadial.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let W := B ⁻¹' (U ∩ V)
  have hW : IsOpen W := (hU.inter hV).preimage hB.continuous
  let f := cylinderProjection a
  let C := f ∘ B
  have hCc : Continuous C := (cylinderProjection_continuous a).comp hB.continuous
  have hCo : IsOpenMap C := (cylinderProjection_open a).comp hB.isOpenMap
  have hCi : InjOn C W := by
    intro u hu v hv he
    have hu' : B u ∈ U ∩ V := hu
    have hv' : B v ∈ U ∩ V := hv
    exact hB.injective (hi hu'.1 hv'.1 he)
  have hK : ∀ u ∈ W, C u ∈ range ξ.path ↔ u.1.val = 0 := by
    intro u hu
    have hu' : B u ∈ U ∩ V := hu
    exact hfix (B u) hu'.2
  have hP (u : Radial × UnitAddCircle) (hu : u ∈ W) (hm : C u ∈ range p) :
      B u ∈ range Q := by
    have hu' : B u ∈ U ∩ V := hu
    exact hQr.subset ((hmov (B u) hu'.1).mp hm)
  have hwB : B (CutTopologyCuffCylinder.center, w.2) = w := by
    change ((0 : ℝ), w.2) = w
    exact Prod.ext hw₀.symm rfl
  have hwW : (CutTopologyCuffCylinder.center, w.2) ∈ W := by
    change B (CutTopologyCuffCylinder.center, w.2) ∈ U ∩ V
    rw [hwB]
    exact ⟨hwU, hwV⟩
  have hside : (∀ u ∈ W, C u ∈ range p → u.1.val ≤ 0) ∨
      (∀ u ∈ W, C u ∈ range p → 0 ≤ u.1.val) :=
    hsides.imp (fun h u hu hm => h (B u) (hP u hu hm))
      (fun h u hu hm => h (B u) (hP u hu hm))
  have hcontact : f w ∈ range p ∩ range ξ.path :=
    ⟨(hmov w hwU).mpr (hQr.symm.subset hw), (hfix w hwV).mpr hw₀⟩
  have hOne := one_sided_of_signed_slit C hCc hCo hW hCi hK hside hwW
  have he : C (CutTopologyCuffCylinder.center, w.2) = f w := congrArg f hwB
  exact no_one_sided_contact_in_fixed_chart p hfinite hmin hcontact (he ▸ hOne)

end Bolza.G4TorusSidesMinimumCoreContact

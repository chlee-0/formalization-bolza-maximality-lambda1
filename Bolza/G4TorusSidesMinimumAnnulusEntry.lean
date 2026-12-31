/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesMinimumTangency
public import Bolza.G4TorusSidesSelectedLiftGerm
public import Bolza.G4TorusSidesOneSidedSlit
import all Bolza.G4AmbientBridgeAvoidance

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMinimumAnnulusEntry

open Set Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4AmbientBridgeCylinder
open G4AmbientBridgeAvoidance (range_projection)
open G4TorusSidesContactMinimum (IsContactMinimum)
open G4TorusSidesMinimumTangency (no_one_sided_contact_at_minimum)
open G4TorusSidesOneSidedSlit (one_sided_of_signed_slit)
open G4TorusSidesSelectedLiftGerm (exists_selected_lift_germ)
open scoped UpperHalfPlane

/-- The fixed trace enters the positive side of a collar of the
selected lift when there is a contact at a finite minimum. -/
theorem exists_interior_fixed_contact {X : Surface} {g : X.group}
    (a : AxisData X g) {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) {K : Set X.carrier}
    (hfinite : (range p ∩ K).Finite) (hmin : IsContactMinimum p K)
    (hne : (range p ∩ K).Nonempty)
    (G : C(ℝ, ℍ)) (hpr : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {A : Set Cylinder} (F : Radial × UnitAddCircle → Cylinder) (hF : IsOpenEmbedding F)
    (hcore : range (fun θ : UnitAddCircle => F (CutTopologyCuffCylinder.center, θ)) =
      range (cylinderPoint a ∘ G))
    (hhalf : ∀ v, 0 < v.1.val → F v ∈ interior A) :
    ∃ w ∈ interior A, cylinderProjection a w ∈ K := by
  by_contra hn
  obtain ⟨z, hzP, hzK⟩ := hne
  obtain ⟨t, ht⟩ := (range_projection p G hpr hG).symm.subset hzP
  let w := cylinderPoint a (G t)
  have hw : w ∈ range (cylinderPoint a ∘ G) := mem_range_self t
  have hwz : cylinderProjection a w = z := (cylinderProjection_point a (G t)).trans ht
  obtain ⟨θ, hθ⟩ := hcore.symm.subset hw
  change F (CutTopologyCuffCylinder.center, θ) = w at hθ
  obtain ⟨U, hU, hwU, hUi, hUgerm⟩ := exists_selected_lift_germ a p hp G hpr hG hw
  let V := F ⁻¹' U
  let D := cylinderProjection a ∘ F
  have hV : IsOpen V := hU.preimage hF.continuous
  have hc : Continuous D := (cylinderProjection_continuous a).comp hF.continuous
  have ho : IsOpenMap D := (cylinderProjection_open a).comp hF.isOpenMap
  have hi : InjOn D V := by
    intro u hu v hv he
    exact hF.injective (hUi hu hv he)
  have hmark : ∀ v ∈ V, D v ∈ range p ↔ v.1.val = 0 := by
    intro v hv
    change cylinderProjection a (F v) ∈ range p ↔ v.1.val = 0
    rw [hUgerm (F v) hv, ← hcore]
    constructor
    · rintro ⟨φ, hφ⟩
      exact (congrArg (fun u : Radial × UnitAddCircle => u.1.val) (hF.injective hφ)).symm
    · intro hv₀
      have he : (CutTopologyCuffCylinder.center, v.2) = v := Prod.ext (Subtype.ext hv₀.symm) rfl
      exact ⟨v.2, congrArg F he⟩
  have hside : ∀ v ∈ V, D v ∈ K → v.1.val ≤ 0 :=
    fun v _ hv => le_of_not_gt (fun hpos => hn ⟨F v, hhalf v hpos, hv⟩)
  have hθV : (CutTopologyCuffCylinder.center, θ) ∈ V := by
    change F (CutTopologyCuffCylinder.center, θ) ∈ U
    rwa [hθ]
  have hOne := one_sided_of_signed_slit D hc ho hV hi hmark (Or.inl hside) hθV
  have hDz : D (CutTopologyCuffCylinder.center, θ) = z := (congrArg (cylinderProjection a) hθ).trans hwz
  exact no_one_sided_contact_at_minimum p hp hfinite hmin z ⟨hzP, hzK⟩ (hDz ▸ hOne)

end Bolza.G4TorusSidesMinimumAnnulusEntry

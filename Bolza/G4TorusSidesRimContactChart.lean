/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCollarSide
public import Bolza.G4TorusSidesOneSidedSlit
import Bolza.G4TorusSidesHalfChart
import Bolza.G4TorusSidesSlitParameter

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesRimContactChart

open Set Topology PaperSkeleton.Model PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4TorusSidesCollarSide (collarCore)
open G4TorusSidesSlitCuffChart (slitDomain slitDomain_open)
open G4TorusSidesSlitParameter
open G4TorusSidesHalfChart (exists_inward_half_chart)
open G4TorusSidesOneSidedSlit (one_sided_of_signed_slit)
open G4TorusSidesIsolatedTangency (OneSidedContact)

/-- A rim contact in a flat bank germ is one-sided when the other
trace misses the interior. Work in a local sheet of the projection
and use the native signed collar of the bank. -/
theorem one_sided_of_empty_rim_window {Y : Type*} [TopologicalSpace Y] {X : Surface}
    {f : Y → X.carrier} (hf : Continuous f) (ho : IsOpenMap f)
    {A W : Set Y} (hA : IsClosed A) (hW : IsOpen W) (hi : InjOn f W)
    {P K : Set X.carrier} {y : Y} (hy : y ∈ W) (hyA : y ∈ closure (interior A))
    (hyP : f y ∈ P) (hbank : ∀ w ∈ W, w ∈ frontier A ↔ f w ∈ P)
    (hmiss : ∀ w ∈ interior A, f w ∉ K)
    (C : Radial × UnitAddCircle → X.carrier) (hC : IsOpenEmbedding C)
    (hcore : collarCore C = P) : OneSidedContact P K (f y) := by
  let q : W → X.carrier := f ∘ Subtype.val
  have hq : IsOpenEmbedding q := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.comp continuous_subtypeVal) (fun u v h => Subtype.ext (hi u.property v.property h))
    (ho.comp hW.isOpenEmbedding_subtypeVal.isOpenMap)
  let Q := hq.isEmbedding.toHomeomorph
  obtain ⟨θ, hθ⟩ := hcore.symm.subset hyP
  change C (CutTopologyCuffCylinder.center, θ) = f y at hθ
  obtain ⟨b, z, hz⟩ := exists_slitParameter_center θ
  let T := (C ∘ slitParameter b) ⁻¹' range q
  have hT : IsOpen T := hq.isOpen_range.preimage
    (hC.continuous.comp (slitParameter_openEmbedding b).continuous)
  let j : T → Radial × UnitAddCircle := slitParameter b ∘ Subtype.val
  have hj : IsOpenEmbedding j := (slitParameter_openEmbedding b).comp hT.isOpenEmbedding_subtypeVal
  let i : T → ℂ := (Subtype.val : slitDomain b → ℂ) ∘ Subtype.val
  have hii : IsOpenEmbedding i :=
    (slitDomain_open b).isOpenEmbedding_subtypeVal.comp hT.isOpenEmbedding_subtypeVal
  let D := hii.isEmbedding.toHomeomorph
  let O := range i
  have hO : IsOpen O := hii.isOpen_range
  let J : O → Radial × UnitAddCircle := j ∘ D.symm
  have hJ : IsOpenEmbedding J := hj.comp D.symm.isOpenEmbedding
  have hheight (u : O) : (J u).1.val = u.val.im :=
    congrArg Complex.im (congrArg Subtype.val (D.apply_symm_apply u))
  let R (u : O) : range q := ⟨C (J u), (D.symm u).property⟩
  have hR : IsOpenEmbedding R :=
    IsOpenEmbedding.of_comp R hq.isOpen_range.isOpenEmbedding_subtypeVal (hC.comp hJ)
  let F : O → Y := Subtype.val ∘ Q.symm ∘ R
  have hF : IsOpenEmbedding F :=
    hW.isOpenEmbedding_subtypeVal.comp (Q.symm.isOpenEmbedding.comp hR)
  have hFW (u : O) : F u ∈ W := (Q.symm (R u)).property
  have hproj (u : O) : f (F u) = C (J u) :=
    congrArg Subtype.val (Q.apply_symm_apply (R u))
  have hmark (v : Radial × UnitAddCircle) : C v ∈ P ↔ v.1.val = 0 := by
    rw [← hcore]
    constructor
    · rintro ⟨φ, hφ⟩
      exact (congrArg (fun t : Radial × UnitAddCircle => t.1.val) (hC.injective hφ)).symm
    · intro hv
      have he : (CutTopologyCuffCylinder.center, v.2) = v := Prod.ext (Subtype.ext hv.symm) rfl
      exact ⟨v.2, congrArg C he⟩
  have hfront (u : O) : F u ∈ frontier A ↔ u.val.im = 0 := by
    rw [hbank (F u) (hFW u), hproj, hmark, hheight]
  have hzT : z ∈ T := by
    change C (slitParameter b z) ∈ range q
    rw [hz, hθ]
    exact ⟨⟨y, hy⟩, rfl⟩
  let u := D ⟨z, hzT⟩
  have huJ : J u = (CutTopologyCuffCylinder.center, θ) := by
    change j (D.symm (D ⟨z, hzT⟩)) = _
    rw [D.symm_apply_apply]
    exact hz
  have huF : F u = y := hi (hFW u) hy (by rw [hproj, huJ, hθ])
  obtain ⟨V, hV, hu, hsides⟩ := exists_inward_half_chart hO F hF hA u (huF.symm ▸ hyA) hfront
  let S := J '' V
  have hS : IsOpen S := hJ.isOpenMap _ hV
  have hcenter : (CutTopologyCuffCylinder.center, θ) ∈ S := ⟨u, hu, huJ⟩
  have hside : (∀ v ∈ S, C v ∈ K → v.1.val ≤ 0) ∨
      (∀ v ∈ S, C v ∈ K → 0 ≤ v.1.val) := by
    rcases hsides with hs | hs
    · apply Or.inl
      rintro _ ⟨w, hw, rfl⟩ hk
      apply le_of_not_gt
      intro h
      exact hmiss (F w) (hs w hw ((hheight w) ▸ h)) ((hproj w).symm ▸ hk)
    · apply Or.inr
      rintro _ ⟨w, hw, rfl⟩ hk
      apply le_of_not_gt
      intro h
      exact hmiss (F w) (hs w hw ((hheight w) ▸ h)) ((hproj w).symm ▸ hk)
  rw [← hθ]
  exact one_sided_of_signed_slit C hC.continuous hC.isOpenMap hS hC.injective.injOn
    (fun v _ => hmark v) hside hcenter

end Bolza.G4TorusSidesRimContactChart

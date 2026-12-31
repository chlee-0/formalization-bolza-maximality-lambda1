/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutSignedExtension
public import Bolza.TorusTwoHoledCutCompatibleCore
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedLift

open Set Filter Topology Metric Model Geodesics ClosedGeodesicsLoops
open CutTopologyCuffCylinder (Radial)
open CutTopologyHalfPatches (signedValue)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutSignedExtension TorusTwoHoledCutCompatibleCore
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

def indexedSignedDomain (A : Collars c) (b : Fin n × Bool) : Set ℍ :=
  {u | ∃ hu : X.projection u ∈ A.tube b.1,
    0 ≤ signedValue b.2 (radius A b.1 ⟨X.projection u, hu⟩)}

def indexedTubePoint (A : Collars c) (b : Fin n × Bool) (u : indexedSignedDomain A b) : A.tube b.1 :=
  ⟨X.projection u.val, u.property.choose⟩

def indexedSignedChart (A : Collars c) (b : Fin n × Bool) (u : indexedSignedDomain A b) : X.carrier :=
  extendSigned A b.1 b.2 (indexedTubePoint A b u)

theorem indexedSignedChart_continuous (A : Collars c) (b : Fin n × Bool) :
    Continuous (indexedSignedChart A b) :=
  (extendSigned_continuous A b.1 b.2).comp
    (((projection_continuous X).comp continuous_subtypeVal).subtype_mk _)

theorem indexedSignedDomain_deck (A : Collars c) (b : Fin n × Bool) (g : X.group) (u : ℍ)
    (hu : u ∈ indexedSignedDomain A b) : (g : ℍ ≃ᵢ ℍ) u ∈ indexedSignedDomain A b := by
  obtain ⟨ht, hs⟩ := hu
  have he := projection_invariant X g u
  refine ⟨he.symm ▸ ht, ?_⟩
  have h : (⟨X.projection ((g : ℍ ≃ᵢ ℍ) u), he.symm ▸ ht⟩ : A.tube b.1) =
      ⟨X.projection u, ht⟩ := Subtype.ext he
  rw [h]
  exact hs

theorem indexed_strict_signed_offCuff (A : Collars c) (b : Fin n × Bool)
    (u : indexedSignedDomain A b) (hu : 0 < signedValue b.2 (radius A b.1 (indexedTubePoint A b u))) :
    X.projection u.val ∈ clearAt A 0 := by
  rw [clearAt_zero A]
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  by_cases he : i = b.1
  · rw [he] at hi
    have hr := (radius_zero_iff A b.1 (indexedTubePoint A b u)).mpr hi
    cases hb : b.2 <;> simp [signedValue, hr, hb] at hu
  · have ht : X.projection u.val ∈ A.tube i := by
      rw [← A.centerTrace i] at hi
      obtain ⟨θ, hθ⟩ := hi
      exact hθ ▸ (A.chart i (CutTopologyCuffCylinder.center, θ)).property
    exact Set.disjoint_left.mp (A.disjointTube he) ht (indexedTubePoint A b u).property

private theorem small_signed_radial (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Radial, u ∈ ball CutTopologyCuffCylinder.center ε ∧ 0 < signedValue b u.val := by
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  cases b
  · have hR : -δ ∈ Radial := ⟨by linarith, by linarith⟩
    refine ⟨⟨-δ, hR⟩, ?_, ?_⟩
    · change dist (-δ) 0 < ε
      rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
    · change 0 < -(-δ)
      rwa [neg_neg]
  · have hR : δ ∈ Radial := ⟨by linarith, by linarith⟩
    refine ⟨⟨δ, hR⟩, ?_, hδ⟩
    change dist δ 0 < ε
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ]

/-- Every point of the weak signed lift, including a point of the cuff
itself, is approached by strict points of that bank. -/
theorem indexed_strict_signed_dense (A : Collars c) (b : Fin n × Bool) (z : indexedSignedDomain A b) :
    z ∈ closure {u : indexedSignedDomain A b | 0 < signedValue b.2 (radius A b.1 (indexedTubePoint A b u))} := by
  let v := indexedTubePoint A b z
  by_cases hpos : 0 < signedValue b.2 (radius A b.1 v)
  · exact subset_closure hpos
  have hz0 : signedValue b.2 (radius A b.1 v) = 0 :=
    le_antisymm (le_of_not_gt hpos) z.property.choose_spec
  have hr0 : radius A b.1 v = 0 := by
    cases hb : b.2 <;> simpa [signedValue, hb] using hz0
  apply closure_subtype.mpr
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨U, hUW, hU, hzU⟩ := _root_.mem_nhds_iff.mp hW
  let V := X.projection '' U
  have hV : IsOpen V := (projection_covering X).isOpenMap _ hU
  let θ := ((A.chart b.1).symm v).2
  let F (r : Radial) : X.carrier := (A.chart b.1 (r, θ)).val
  have hF : Continuous F :=
    continuous_subtypeVal.comp ((A.chart b.1).continuous.comp (continuous_id.prodMk continuous_const))
  have hcenter : F CutTopologyCuffCylinder.center = X.projection z.val := by
    change (A.chart b.1 (CutTopologyCuffCylinder.center, θ)).val = v.val
    have he : (CutTopologyCuffCylinder.center, θ) = (A.chart b.1).symm v :=
      Prod.ext (Subtype.ext hr0.symm) rfl
    rw [he, (A.chart b.1).apply_symm_apply]
  have hctr : CutTopologyCuffCylinder.center ∈ F ⁻¹' V := by
    change F CutTopologyCuffCylinder.center ∈ V
    rw [hcenter]
    exact mem_image_of_mem _ hzU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.preimage hF) CutTopologyCuffCylinder.center hctr
  obtain ⟨r, hr, hs⟩ := small_signed_radial b.2 hε
  obtain ⟨u, hu, he⟩ : F r ∈ X.projection '' U := hball hr
  have hT : X.projection u ∈ A.tube b.1 := he.symm ▸ (A.chart b.1 (r, θ)).property
  have hc : (⟨X.projection u, hT⟩ : A.tube b.1) = A.chart b.1 (r, θ) := Subtype.ext he
  have hrad : radius A b.1 ⟨X.projection u, hT⟩ = r.val := by
    rw [hc]
    change ((A.chart b.1).symm (A.chart b.1 (r, θ))).1.val = r.val
    rw [(A.chart b.1).symm_apply_apply]
  have hp : 0 < signedValue b.2 (radius A b.1 ⟨X.projection u, hT⟩) := hrad.symm ▸ hs
  let w : indexedSignedDomain A b := ⟨u, hT, hp.le⟩
  have hw : 0 < signedValue b.2 (radius A b.1 (indexedTubePoint A b w)) := hp
  exact ⟨u, hUW hu, ⟨w, hw, rfl⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedLift

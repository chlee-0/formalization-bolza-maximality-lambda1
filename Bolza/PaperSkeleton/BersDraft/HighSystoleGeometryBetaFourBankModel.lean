/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutModelBoundary
public import Bolza.CutMeshPlanarNormalPlaneInSphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModel

open Set Metric Topology
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open CutMeshPlanarNormalPlaneInSphere

/-- The closed complementary caps of the four-holed model, with the
exterior cap at index zero. -/
def modelCap (i : Fin 4) : Set (OnePoint Plane) :=
  if i = 0 then (includePlane '' ball (modelCenter i) (modelRadius i))ᶜ
  else includePlane '' closedBall (modelCenter i) (modelRadius i)

private theorem radius_pos (i : Fin 4) : 0 < modelRadius i := by
  fin_cases i <;> norm_num [modelRadius]

private theorem modelCap_interior (i : Fin 4) :
    interior (modelCap i) =
      if i = 0 then (includePlane '' closedBall (modelCenter i) (modelRadius i))ᶜ
      else includePlane '' ball (modelCenter i) (modelRadius i) := by
  by_cases h : i = 0
  · rw [modelCap, if_pos h, if_pos h, interior_compl,
      closure_includePlane_ball _ (radius_pos i).ne']
  · rw [modelCap, if_neg h, if_neg h, interior_includePlane_image,
      interior_closedBall _ (radius_pos i).ne']

theorem modelCap_frontier (i : Fin 4) :
    frontier (modelCap i) = includePlane '' sphere (modelCenter i) (modelRadius i) := by
  by_cases h : i = 0
  · rw [modelCap, if_pos h, frontier_compl, frontier_includePlane_ball _ (radius_pos i).ne']
  · rw [modelCap, if_neg h, frontier_includePlane_closedBall _ (radius_pos i).ne']

private theorem finite_avoids_caps (p : Plane) :
    (∀ i : Fin 4, includePlane p ∉ interior (modelCap i)) ↔ p ∈ fourHoledRegion := by
  have h₀ : includePlane p ∉ interior (modelCap 0) ↔ ‖p‖ ≤ 4 := by
    rw [modelCap_interior, if_pos rfl]
    simp [modelCenter, modelRadius, includePlane_mem_image_iff, mem_closedBall_zero_iff]
  have h₁ : includePlane p ∉ interior (modelCap 1) ↔ (1 / 2 : ℝ) ≤ ‖p - (-2, 0)‖ := by
    rw [modelCap_interior, if_neg (by decide +kernel : (1 : Fin 4) ≠ 0)]
    simp [modelCenter, modelRadius, includePlane_mem_image_iff, mem_ball, dist_eq_norm]
  have h₂ : includePlane p ∉ interior (modelCap 2) ↔ (1 / 2 : ℝ) ≤ ‖p‖ := by
    rw [modelCap_interior, if_neg (by decide +kernel : (2 : Fin 4) ≠ 0)]
    simp [modelCenter, modelRadius, includePlane_mem_image_iff, mem_ball, dist_eq_norm]
  have h₃ : includePlane p ∉ interior (modelCap 3) ↔ (1 / 2 : ℝ) ≤ ‖p - (2, 0)‖ := by
    rw [modelCap_interior, if_neg (by decide +kernel : (3 : Fin 4) ≠ 0)]
    simp [modelCenter, modelRadius, includePlane_mem_image_iff, mem_ball, dist_eq_norm]
  constructor
  · exact fun h => ⟨h₀.mp (h 0), h₁.mp (h 1), h₂.mp (h 2), h₃.mp (h 3)⟩
  · intro hp i
    change ‖p‖ ≤ 4 ∧ (1 / 2 : ℝ) ≤ ‖p - (-2, 0)‖ ∧
      (1 / 2 : ℝ) ≤ ‖p‖ ∧ (1 / 2 : ℝ) ≤ ‖p - (2, 0)‖ at hp
    fin_cases i
    · exact h₀.mpr hp.1
    · exact h₁.mpr hp.2.1
    · exact h₂.mpr hp.2.2.1
    · exact h₃.mpr hp.2.2.2

theorem modelCap_complement_interiors :
    (⋃ i, interior (modelCap i))ᶜ = includePlane '' fourHoledRegion := by
  ext z
  induction z using OnePoint.rec with
  | infty =>
    have hi : (OnePoint.infty : OnePoint Plane) ∈ interior (modelCap 0) := by
      rw [modelCap_interior, if_pos rfl]
      rintro ⟨p, _, hp⟩
      exact OnePoint.coe_ne_infty p hp
    constructor
    · intro h
      exact (h (mem_iUnion.mpr ⟨0, hi⟩)).elim
    · rintro ⟨p, _, hp⟩
      exact (OnePoint.coe_ne_infty p hp).elim
  | coe p =>
    rw [includePlane_mem_image_iff]
    simpa only [mem_compl_iff, mem_iUnion, not_exists] using finite_avoids_caps p

private theorem exists_model_chart {Z : Type} [TopologicalSpace Z] (f : Z → OnePoint Plane)
    (hf : IsEmbedding f) (hr : range f = (⋃ i, interior (modelCap i))ᶜ) :
    ∃ E : Z ≃ₜ fourHoledRegion, ∀ z, includePlane (E z).val = f z := by
  let P : fourHoledRegion → OnePoint Plane := fun p => includePlane p.val
  have hp : IsEmbedding P := includePlane_embedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hpR : range P = includePlane '' fourHoledRegion := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, h, rfl⟩
      exact ⟨⟨p, h⟩, rfl⟩
  let I := Homeomorph.setCongr (hr.trans (modelCap_complement_interiors.trans hpR.symm))
  let E := hf.toHomeomorph.trans (I.trans hp.toHomeomorph.symm)
  refine ⟨E, fun z => ?_⟩
  change P (hp.toHomeomorph.symm (I (hf.toHomeomorph z))) = f z
  exact congrArg Subtype.val (hp.toHomeomorph.apply_symm_apply (I (hf.toHomeomorph z)))

/-- Restrict the normalized sphere chart to the compact model and read
each bank from the corresponding cap frontier. -/
theorem exists_model_comparison {Z ι : Type} [TopologicalSpace Z] (f : Z → OnePoint Plane)
    (hf : IsEmbedding f) (hr : range f = (⋃ i, interior (modelCap i))ᶜ)
    (label : ι → Fin 4) (banks : ι → Set Z)
    (hb : ∀ i, f '' banks i = frontier (modelCap (label i))) :
    ∃ E : Z ≃ₜ fourHoledRegion, ∀ i, E '' banks i = modelBank (label i) := by
  obtain ⟨E, hE⟩ := exists_model_chart f hf hr
  have hmem (i : ι) (z : Z) : E z ∈ modelBank (label i) ↔ z ∈ banks i := by
    change (E z).val ∈ sphere (modelCenter (label i)) (modelRadius (label i)) ↔ z ∈ banks i
    rw [← includePlane_mem_image_iff, ← modelCap_frontier, hE, ← hb i]
    constructor
    · rintro ⟨w, hw, h⟩
      exact hf.injective h ▸ hw
    · exact mem_image_of_mem f
  refine ⟨E, fun i => ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hmem i z).mpr hz
  · intro hp
    refine ⟨E.symm p, (hmem i (E.symm p)).mp ?_, E.apply_symm_apply p⟩
    rwa [E.apply_symm_apply]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModel

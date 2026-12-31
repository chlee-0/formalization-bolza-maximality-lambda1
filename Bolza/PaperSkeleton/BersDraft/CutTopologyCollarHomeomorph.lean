/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarCover
import Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCollarHomeomorph

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCollarRegions CutTopologyHalfPatches CutTopologyOpenGluing CutTopologyCollarCover
open CutTopologyRadialCompression

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private def radialChart : (Ioo (0 : ℝ) 2 × UnitAddCircle) ≃ₜ (Ioo (1 : ℝ) 2 × UnitAddCircle) :=
  positiveCompression.prodCongr (Homeomorph.refl UnitAddCircle)

private def compressionPatch (A : CuffCollars c) : PatchIndex → Patch X.carrier
  | none => ⟨_, _, clearAt_open A (by norm_num : (3 / 2 : ℝ) < 2),
      clearAt_open A (by norm_num : (3 / 2 : ℝ) < 2), Homeomorph.refl (clearAt A (3 / 2))⟩
  | some q => Patch.ofEmbeddings (halfMap_openEmbedding A (le_rfl : (0 : ℝ) ≤ 0) q)
      (halfMap_openEmbedding A zero_le_one q) radialChart

private theorem patch_source (A : CuffCollars c) (i : PatchIndex) :
    (compressionPatch A i).source = collarCover A (le_rfl : (0 : ℝ) ≤ 0) i := by
  cases i <;> rfl

private theorem patch_target (A : CuffCollars c) (i : PatchIndex) :
    (compressionPatch A i).target = collarCover A (zero_le_one : (0 : ℝ) ≤ 1) i := by
  cases i <;> rfl

private theorem patch_fixed (A : CuffCollars c) (q : Fin 3 × Bool) (x : X.carrier)
    (hx : x ∈ (compressionPatch A (some q)).source) (hw : x ∈ clearAt A (3 / 2)) :
    ((compressionPatch A (some q)).chart ⟨x, hx⟩).val = x := by
  have h : x ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) := hx
  obtain ⟨p, rfl⟩ := h
  have hr := (halfMap_mem_clearAt A (le_rfl : (0 : ℝ) ≤ 0) q p).mp hw
  have hp : (radialChart p).1.val = p.1.val := positiveCompression_fixed p.1 hr.le
  refine (Patch.ofEmbeddings_apply (halfMap_openEmbedding A le_rfl q)
    (halfMap_openEmbedding A zero_le_one q) radialChart p).trans ?_
  change ambientChart A q.1 (halfRadius zero_le_one q.2 (radialChart p).1, p.2) =
    ambientChart A q.1 (halfRadius (le_rfl : (0 : ℝ) ≤ 0) q.2 p.1, p.2)
  exact congrArg (ambientChart A q.1) (Prod.ext (Subtype.ext (congrArg (signedValue q.2) hp)) rfl)

private theorem patch_symm_fixed (A : CuffCollars c) (q : Fin 3 × Bool) (x : X.carrier)
    (hx : x ∈ (compressionPatch A (some q)).target) (hw : x ∈ clearAt A (3 / 2)) :
    ((compressionPatch A (some q)).chart.symm ⟨x, hx⟩).val = x := by
  have h : x ∈ range (halfMap A (zero_le_one : (0 : ℝ) ≤ 1) q) := hx
  obtain ⟨p, rfl⟩ := h
  have hr := (halfMap_mem_clearAt A (zero_le_one : (0 : ℝ) ≤ 1) q p).mp hw
  have hp : (radialChart.symm p).1.val = p.1.val := positiveCompression_symm_fixed p.1 hr.le
  refine (Patch.ofEmbeddings_symm_apply (halfMap_openEmbedding A le_rfl q)
    (halfMap_openEmbedding A zero_le_one q) radialChart p).trans ?_
  change ambientChart A q.1 (halfRadius (le_rfl : (0 : ℝ) ≤ 0) q.2 (radialChart.symm p).1, p.2) =
    ambientChart A q.1 (halfRadius zero_le_one q.2 p.1, p.2)
  exact congrArg (ambientChart A q.1) (Prod.ext (Subtype.ext (congrArg (signedValue q.2) hp)) rfl)

/-- Compress the six open half-tubes into the interior of the compact core. -/
theorem cuffComplement_homeomorph_coreInterior (A : CuffCollars c) :
    Nonempty (((⋃ i, range (c i).path)ᶜ : Set X.carrier) ≃ₜ interior (truncatedCore A)) := by
  have hU : (⋃ i, (compressionPatch A i).source) = clearAt A 0 := by
    simp only [patch_source]
    exact collarCover_union A le_rfl (by norm_num)
  have hV : (⋃ i, (compressionPatch A i).target) = clearAt A 1 := by
    simp only [patch_target]
    exact collarCover_union A zero_le_one (by norm_num)
  have ha := agree_of_fixed_exterior A le_rfl (compressionPatch A) (patch_source A)
    (fun _ _ => rfl) (patch_fixed A)
  have hb : Agree (fun i => (compressionPatch A i).symm) :=
    agree_of_fixed_exterior A zero_le_one (fun i => (compressionPatch A i).symm)
      (patch_target A) (fun _ _ => rfl) (patch_symm_fixed A)
  obtain ⟨e, _⟩ := exists_glued_homeomorph _ hU hV ha hb
  exact ⟨(Homeomorph.setCongr (clearAt_zero A).symm).trans
    (e.trans (Homeomorph.setCongr (clearAt_one A)))⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCollarHomeomorph

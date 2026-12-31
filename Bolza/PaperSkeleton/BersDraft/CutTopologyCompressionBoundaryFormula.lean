/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyClosedHalfCompression
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarCover
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCompressionBoundaryFormula

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCutCore
open CutTopologyCollarRegions CutTopologyHalfPatches CutTopologyOpenGluing CutTopologyCollarCover
open CutTopologyClosedRadialCompression CutTopologyClosedHalfCompression CutTopologyCoreLocal

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private def radialChart : (Ioo (0 : ℝ) 2 × UnitAddCircle) ≃ₜ (Ioo (1 : ℝ) 2 × UnitAddCircle) :=
  radialInteriorEquiv.prodCongr (Homeomorph.refl UnitAddCircle)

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
  have hp : (radialChart p).1.val = p.1.val :=
    (radialInteriorEquiv_val p.1).trans (compressRadius_fixed hr.le)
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
  have hp : (radialChart.symm p).1.val = p.1.val := radialInteriorEquiv_symm_fixed p.1 hr.le
  refine (Patch.ofEmbeddings_symm_apply (halfMap_openEmbedding A le_rfl q)
    (halfMap_openEmbedding A zero_le_one q) radialChart p).trans ?_
  change ambientChart A q.1 (halfRadius (le_rfl : (0 : ℝ) ≤ 0) q.2 (radialChart.symm p).1, p.2) =
    ambientChart A q.1 (halfRadius zero_le_one q.2 p.1, p.2)
  exact congrArg (ambientChart A q.1) (Prod.ext (Subtype.ext (congrArg (signedValue q.2) hp)) rfl)

/-- The collar homeomorphism can be chosen with the explicit map on each
open half-collar, so it has the prescribed signed boundary extension. -/
theorem exists_compression_with_closed_half_formula (A : CuffCollars c) :
    ∃ e : cuffComplement c ≃ₜ interior (truncatedCore A),
      ∀ (q : Fin 3 × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle)
        (hp : halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p ∈ cuffComplement c),
        (e ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p, hp⟩).val =
          closedHalfCompression A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2) := by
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
  obtain ⟨e, he⟩ := exists_glued_homeomorph _ hU hV ha hb
  let f : cuffComplement c ≃ₜ interior (truncatedCore A) :=
    (Homeomorph.setCongr (clearAt_zero A).symm).trans (e.trans (Homeomorph.setCongr (clearAt_one A)))
  refine ⟨f, ?_⟩
  intro q p hp
  let u : clearAt A 0 := ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p,
    (halfMap_mem_clearAt A le_rfl q p).mpr p.1.property.1⟩
  have hu : u.val ∈ (compressionPatch A (some q)).source := mem_range_self p
  change (e u).val = _
  refine (he (some q) u hu).trans ?_
  refine (Patch.ofEmbeddings_apply (halfMap_openEmbedding A le_rfl q)
    (halfMap_openEmbedding A zero_le_one q) radialChart p).trans ?_
  exact (closedHalfCompression_eq_open A q p).symm

/-- Choose the compact cut core with the collar compression used in the
closed half-collar maps. -/
theorem exists_cutCore_with_closed_half_formula (A : CuffCollars c) :
    ∃ C : CutCore A,
      ∀ (q : Fin 3 × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle)
        (hp : halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p ∈ cuffComplement c),
        (C.compression ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p, hp⟩).val =
          closedHalfCompression A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2) := by
  letI componentsFinite : Finite (ConnectedComponents (truncatedCore A)) := finite_coreComponents A
  obtain ⟨e, he⟩ := exists_compression_with_closed_half_formula A
  exact ⟨⟨_, (Finite.equivFin (ConnectedComponents (truncatedCore A))).symm, e⟩, he⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCompressionBoundaryFormula

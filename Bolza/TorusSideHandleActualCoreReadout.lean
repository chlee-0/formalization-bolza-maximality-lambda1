/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCompatibleCore
public import Bolza.TorusSideHandleClosedReadout
import Bolza.TorusSideHandleCollarCollapse
import all Bolza.TorusTwoHoledCutCompressionFormula
import all Bolza.TorusTwoHoledCutIndexedCompression
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleActualCoreReadout

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (halfRadius)
open PaperSkeleton.BersDraft.CutTopologyOpenGluing
open PaperSkeleton.BersDraft.CutTopologyRadialCompression (positiveCompression)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open TorusTwoHoledCutClosedHalf TorusTwoHoledCutIndexedCompression
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutCompressionFormula
open TorusSideHandleCollarCollapse TorusSideHandleRadialCollapse TorusSideHandleClosedReadout

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

private theorem collapse_closedHalf (F : C(X.carrier, X.carrier))
    (hTube : ∀ (i : Fin n) (u : Radial × UnitAddCircle),
      F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2))
    (q : Fin n × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle) :
    F (closedHalf A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2)) =
      halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p := by
  have hc := (half_patch_formula A q p).symm.trans
    (Patch.ofEmbeddings_apply (halfMap_openEmbedding A le_rfl q)
      (halfMap_openEmbedding A zero_le_one q) radialChart p)
  rw [hc]
  change F (ambientChart A q.1 (halfRadius zero_le_one q.2 (positiveCompression p.1), p.2)) =
    ambientChart A q.1 (halfRadius (le_rfl : (0 : ℝ) ≤ 0) q.2 p.1, p.2)
  rw [hTube, collapseRadius_half, Homeomorph.symm_apply_apply]

private theorem collapse_after_compress (C : Compression A) (F : C(X.carrier, X.carrier))
    (hTube : ∀ (i : Fin n) (u : Radial × UnitAddCircle),
      F (ambientChart A i u) = ambientChart A i (collapseRadius u.1, u.2))
    (hFar : ∀ x ∈ clearAt A (3 / 2), F x = x) (x : clearAt A 0) :
    F (C.map x).val = x.val := by
  by_cases h : ∃ q : Fin n × Bool, x.val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q)
  · obtain ⟨q, p, hp⟩ := h
    have hx : halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p ∈ clearAt A 0 := by
      rw [hp]
      exact x.property
    have he : x = ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p, hx⟩ := Subtype.ext hp.symm
    rw [he, C.onHalf]
    exact collapse_closedHalf F hTube q p
  · have he : (C.map x).val = x.val := (C.preservesHalf x).resolve_right (fun ⟨q, hq, _⟩ => h ⟨q, hq⟩)
    have hc : x.val ∈ ⋃ i, collarCover A (le_rfl : (0 : ℝ) ≤ 0) i := by
      rw [collarCover_union A le_rfl (by norm_num)]
      exact x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hc
    cases i with
    | none => exact (congrArg F he).trans (hFar x.val hi)
    | some q => exact (h ⟨q, hi⟩).elim

/-- The chosen collar formula gives the closed inverse readout
used by the slot developments. -/
theorem exists_actual_core_readout (C : CompatibleCore A) (k : Fin C.core.count) :
    ∃ F : C((C.core.piece k), X.carrier), ExtendsInverseCompression C.core k F := by
  obtain ⟨F, hTube, hFar⟩ := exists_collarCollapse A
  refine ⟨F.comp ⟨Subtype.val, continuous_subtypeVal⟩, fun y => ?_⟩
  let x := (C.core.compress k).symm y
  have hx : x.val ∈ clearAt A 0 := by
    rw [clearAt_zero, ← C.core.cover]
    exact mem_iUnion.mpr ⟨k, x.property⟩
  have he : (C.compression.map ⟨x.val, hx⟩).val = y.val :=
    (C.restriction k x hx).symm.trans
      (congrArg (fun z : interior (C.core.piece k) => z.val) ((C.core.compress k).apply_symm_apply y))
  exact (congrArg F he).symm.trans (collapse_after_compress C.compression F hTube hFar ⟨x.val, hx⟩)

end Bolza.TorusSideHandleActualCoreReadout

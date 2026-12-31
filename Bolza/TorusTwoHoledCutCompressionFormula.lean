/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClosedHalf
public import Bolza.TorusTwoHoledCutIndexedCompression
import all Bolza.TorusTwoHoledCutIndexedCompression
import all Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCompressionFormula

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (halfRadius signedValue)
open PaperSkeleton.BersDraft.CutTopologyOpenGluing
open PaperSkeleton.BersDraft.CutTopologyRadialCompression (positiveCompression)
open PaperSkeleton.BersDraft.CutTopologyClosedRadialCompression (compressRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open TorusTwoHoledCutIndexedCompression TorusTwoHoledCutClosedHalf

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- The glued open compression with the actual radial formula and its
choice of half-collar recorded. -/
structure Compression (A : Collars c) where
  map : clearAt A 0 ≃ₜ clearAt A 1
  preservesHalf : ∀ x : clearAt A 0,
    (map x).val = x.val ∨ ∃ q : Fin n × Bool,
      x.val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) ∧
        (map x).val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q)
  onHalf : ∀ (q : Fin n × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle)
    (h : halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p ∈ clearAt A 0),
    (map ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p, h⟩).val =
      closedHalf A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2)

private theorem half_patch_formula (A : Collars c) (q : Fin n × Bool)
    (p : Ioo (0 : ℝ) 2 × UnitAddCircle) :
    ((compressionPatch A (some q)).chart ⟨halfMap A (le_rfl : (0 : ℝ) ≤ 0) q p, mem_range_self p⟩).val =
      closedHalf A q (⟨p.1.val, p.1.property.1.le, p.1.property.2⟩, p.2) := by
  refine (Patch.ofEmbeddings_apply (halfMap_openEmbedding A le_rfl q)
    (halfMap_openEmbedding A zero_le_one q) radialChart p).trans ?_
  apply congrArg (ambientChart A q.1)
  refine Prod.ext (Subtype.ext ?_) rfl
  change signedValue q.2 (positiveCompression p.1).val = signedValue q.2 (compressRadius p.1.val)
  rfl

theorem exists_compression_formula (A : Collars c) : Nonempty (Compression A) := by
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
  obtain ⟨E, hE⟩ := exists_glued_homeomorph _ hU hV ha hb
  refine ⟨⟨E, ?_, ?_⟩⟩
  · intro x
    have hx : x.val ∈ ⋃ i, (compressionPatch A i).source := hU.symm ▸ x.property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    cases i with
    | none => exact Or.inl (hE none x hi)
    | some q =>
        refine Or.inr ⟨q, hi, ?_⟩
        rw [hE (some q) x hi]
        have hm : ((compressionPatch A (some q)).chart ⟨x.val, hi⟩).val ∈
            range (halfMap A zero_le_one q) :=
          ((compressionPatch A (some q)).chart ⟨x.val, hi⟩).property
        obtain ⟨p, hp⟩ := hm
        let r : Ioo (0 : ℝ) 2 := ⟨p.1.val, zero_lt_one.trans p.1.property.1, p.1.property.2⟩
        exact ⟨(r, p.2), hp⟩
  · intro q p hp
    exact (hE (some q) ⟨_, hp⟩ (mem_range_self p)).trans (half_patch_formula A q p)

end Bolza.TorusTwoHoledCutCompressionFormula

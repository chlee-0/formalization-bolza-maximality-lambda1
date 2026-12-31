/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedHalfTubes
public import Bolza.PaperSkeleton.BersDraft.CutTopologyOpenGluing
import Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedCompression

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (halfRadius signedValue)
open PaperSkeleton.BersDraft.CutTopologyOpenGluing
open PaperSkeleton.BersDraft.CutTopologyRadialCompression
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

abbrev PatchIndex (n : ℕ) := Option (Fin n × Bool)

/-- The off-collar patch and the signed tube patches. -/
def collarCover (A : Collars c) {a : ℝ} (ha : 0 ≤ a) : PatchIndex n → Set X.carrier
  | none => clearAt A (3 / 2)
  | some q => range (halfMap A ha q)

theorem collarCover_union (A : Collars c) {a : ℝ} (ha : 0 ≤ a) (hcut : a ≤ 3 / 2) :
    (⋃ k, collarCover A ha k) = clearAt A a := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    cases k with
    | none => exact clearAt_antitone A hcut hk
    | some q =>
        obtain ⟨p, rfl⟩ := hk
        exact (halfMap_mem_clearAt A ha q p).mpr p.1.property.1
  · intro x hx
    by_cases hwide : x ∈ clearAt A (3 / 2)
    · exact mem_iUnion.mpr ⟨none, hwide⟩
    · change ¬ x ∉ (⋃ i, bandAt A (3 / 2) i) at hwide
      have hband : x ∈ ⋃ i, bandAt A (3 / 2) i := Classical.byContradiction hwide
      obtain ⟨i, u, _, rfl⟩ := mem_iUnion.mp hband
      obtain ⟨b, p, hp⟩ := halfMap_exists A ha i u ((chart_mem_clearAt_iff A a i u).mp hx)
      exact mem_iUnion.mpr ⟨some (i, b), p, hp⟩

/-- Distinct half-tubes are disjoint, so agreement reduces to the patches
that meet the exterior of the closed radial bands. -/
theorem agree_of_fixed_exterior (A : Collars c) {a : ℝ} (ha : 0 ≤ a)
    (P : PatchIndex n → Patch X.carrier) (hs : ∀ k, (P k).source = collarCover A ha k)
    (hidentity : ∀ (x : X.carrier) (hx : x ∈ (P none).source),
      ((P none).chart ⟨x, hx⟩).val = x)
    (hfixed : ∀ (q : Fin n × Bool) (x : X.carrier) (hx : x ∈ (P (some q)).source),
      x ∈ clearAt A (3 / 2) → ((P (some q)).chart ⟨x, hx⟩).val = x) : Agree P := by
  intro i j x hi hj
  cases i with
  | none =>
    cases j with
    | none => exact (hidentity x hi).trans (hidentity x hj).symm
    | some q =>
      have hw : x ∈ clearAt A (3 / 2) := by
        rw [hs none] at hi
        exact hi
      exact (hidentity x hi).trans (hfixed q x hj hw).symm
  | some q =>
    cases j with
    | none =>
      have hw : x ∈ clearAt A (3 / 2) := by
        rw [hs none] at hj
        exact hj
      exact (hfixed q x hi hw).trans (hidentity x hj).symm
    | some q' =>
      have hq : x ∈ range (halfMap A ha q) := by
        rw [hs (some q)] at hi
        exact hi
      have hq' : x ∈ range (halfMap A ha q') := by
        rw [hs (some q')] at hj
        exact hj
      obtain ⟨p, hp⟩ := hq
      obtain ⟨p', hp'⟩ := hq'
      have he := halfMap_label_eq A ha (hp.trans hp'.symm)
      subst q'
      rfl

private def radialChart : (Ioo (0 : ℝ) 2 × UnitAddCircle) ≃ₜ (Ioo (1 : ℝ) 2 × UnitAddCircle) :=
  positiveCompression.prodCongr (Homeomorph.refl UnitAddCircle)

private def compressionPatch (A : Collars c) : PatchIndex n → Patch X.carrier
  | none => ⟨_, _, clearAt_open A (by norm_num : (3 / 2 : ℝ) < 2),
      clearAt_open A (by norm_num : (3 / 2 : ℝ) < 2), Homeomorph.refl (clearAt A (3 / 2))⟩
  | some q => Patch.ofEmbeddings (halfMap_openEmbedding A (le_rfl : (0 : ℝ) ≤ 0) q)
      (halfMap_openEmbedding A zero_le_one q) radialChart

private theorem patch_source (A : Collars c) (i : PatchIndex n) :
    (compressionPatch A i).source = collarCover A (le_rfl : (0 : ℝ) ≤ 0) i := by
  cases i <;> rfl

private theorem patch_target (A : Collars c) (i : PatchIndex n) :
    (compressionPatch A i).target = collarCover A (zero_le_one : (0 : ℝ) ≤ 1) i := by
  cases i <;> rfl

private theorem patch_fixed (A : Collars c) (q : Fin n × Bool) (x : X.carrier)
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

private theorem patch_symm_fixed (A : Collars c) (q : Fin n × Bool) (x : X.carrier)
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

/-- Compress the signed open halves while staying in the same half-tube.
The compression is the identity in the exterior patch. -/
theorem exists_compression (A : Collars c) :
    ∃ E : clearAt A 0 ≃ₜ clearAt A 1, ∀ x : clearAt A 0,
      (E x).val = x.val ∨ ∃ q : Fin n × Bool,
        x.val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) ∧
          (E x).val ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) := by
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
  refine ⟨E, fun x => ?_⟩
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

end Bolza.TorusTwoHoledCutIndexedCompression

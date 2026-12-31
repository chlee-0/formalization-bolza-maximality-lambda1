/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedHalfTubes
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
import all Bolza.PaperSkeleton.BersDraft.CutTopologyHalfPatches
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomIndexedDeletedBasis

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (halfRadius halfRadius_abs signedValue)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
open PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfBox
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private abbrev OuterRadius := Ico (1 : ℝ) 2

private def outerCoord (r : OuterRadius) : Ioo (0 : ℝ) 2 :=
  ⟨r.val, zero_lt_one.trans_le r.property.1, r.property.2⟩

private theorem outerCoord_embedding : IsEmbedding outerCoord :=
  (IsEmbedding.of_comp_iff (g := (Subtype.val : Ioo (0 : ℝ) 2 → ℝ))
    IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal

private theorem half_in_core_iff (A : Collars c) (q : Fin n × Bool)
    (p : Ioo (0 : ℝ) 2 × UnitAddCircle) :
    halfMap A le_rfl q p ∈ truncatedCore A ↔ 1 ≤ p.1.val := by
  constructor
  · intro hp
    by_contra! h
    apply hp
    refine mem_iUnion.mpr ⟨q.1, (halfRadius le_rfl q.2 p.1, p.2), ?_, rfl⟩
    change |(halfRadius le_rfl q.2 p.1).val| < 1
    rw [halfRadius_abs]
    exact h
  · intro hp
    apply sufficiently_far_mem_core
    change 1 ≤ |(halfRadius le_rfl q.2 p.1).val|
    rwa [halfRadius_abs]

private def outerChart (A : Collars c) (q : Fin n × Bool)
    (p : OuterRadius × UnitAddCircle) : truncatedCore A :=
  ⟨halfMap A le_rfl q (outerCoord p.1, p.2),
    (half_in_core_iff A q (outerCoord p.1, p.2)).mpr p.1.property.1⟩

private theorem outerChart_openEmbedding (A : Collars c) (q : Fin n × Bool) :
    IsOpenEmbedding (outerChart A q) := by
  refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : truncatedCore A → X.carrier))
    IsEmbedding.subtypeVal).mp ((halfMap_openEmbedding A le_rfl q).isEmbedding.comp
      (outerCoord_embedding.prodMap IsEmbedding.id)), ?_⟩
  have he : range (outerChart A q) = (Subtype.val : truncatedCore A → X.carrier) ⁻¹'
      range (halfMap A le_rfl q) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(outerCoord p.1, p.2), rfl⟩
    · rintro ⟨p, hp⟩
      have hr := (half_in_core_iff A q p).mp (hp.symm ▸ z.property)
      refine ⟨(⟨p.1.val, hr, p.1.property.2⟩, p.2), Subtype.ext ?_⟩
      exact hp
  rw [he]
  exact (halfMap_openEmbedding A le_rfl q).isOpen_range.preimage continuous_subtypeVal

private def shiftRadius : RadialParameter ≃ₜ OuterRadius := by
  apply (Homeomorph.addLeft (1 : ℝ)).subtype
  intro t
  change (0 ≤ t ∧ t < 1) ↔ 1 ≤ 1 + t ∧ 1 + t < 2
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith

private theorem outerChart_bank (A : Collars c) (q : Fin n × Bool) (θ : UnitAddCircle) :
    (outerChart A q (shiftRadius zeroParam, θ)).val = (A.chart q.1 (signedRadius q.2, θ)).val := by
  change ambientChart A q.1 (halfRadius le_rfl q.2 (outerCoord (shiftRadius zeroParam)), θ) =
    ambientChart A q.1 (signedRadius q.2, θ)
  have hr : halfRadius le_rfl q.2 (outerCoord (shiftRadius zeroParam)) = signedRadius q.2 := by
    apply Subtype.ext
    have h : (shiftRadius zeroParam).val = 1 := by
      change (1 : ℝ) + 0 = 1
      exact add_zero _
    change signedValue q.2 (shiftRadius zeroParam).val = (signedRadius q.2).val
    rw [h]
    cases q.2 <;> rfl
  have hpair : (halfRadius le_rfl q.2 (outerCoord (shiftRadius zeroParam)), θ) =
      (signedRadius q.2, θ) := Prod.ext hr rfl
  exact congrArg (ambientChart A q.1) hpair

/-- The ambient disk or the signed collar half-box gives the deleted
neighborhood basis for the total truncated core, for any cuff count. -/
theorem indexed_core_deleted_basis (A : Collars c) (z : truncatedCore A) : DeletedBasisAt z := by
  by_cases hz : z.val ∈ interior (truncatedCore A)
  · let U := interior (truncatedCore A)
    let j (p : U) : truncatedCore A := ⟨p.val, interior_subset p.property⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : truncatedCore A → X.carrier))
        IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal, ?_⟩
      have he : range j = (Subtype.val : truncatedCore A → X.carrier) ⁻¹' U := by
        ext x
        exact ⟨fun ⟨p, hp⟩ => hp ▸ p.property, fun h => ⟨⟨x.val, h⟩, Subtype.ext rfl⟩⟩
      rw [he]
      exact isOpen_interior.preimage continuous_subtypeVal
    have hU : IsOpen U := isOpen_interior
    have hlocal : DeletedBasisAt (⟨z.val, hz⟩ : U) :=
      of_openEmbedding hU.isOpenEmbedding_subtypeVal (ambient_deleted (X := X) z.val)
    exact to_openEmbedding hj hlocal
  · have hfront : z.val ∈ frontier (truncatedCore A) := ⟨subset_closure z.property, hz⟩
    rw [core_frontier] at hfront
    obtain ⟨q, θ, hθ⟩ := mem_iUnion.mp hfront
    let s := (AddCircle.equivIco (1 : ℝ) 0 θ).val
    let E := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (s - 1 / 2)
    have hs : s ∈ E.source := by
      change s - 1 / 2 < s ∧ s < s - 1 / 2 + 1
      constructor <;> linarith
    let u : RadialParameter × E.source := (zeroParam, ⟨s, hs⟩)
    have hu : DeletedBasisAt u := of_openEmbedding (boxIntoHalf_open E.open_source)
      (halfPlane_boundary_deleted_basis (boxIntoHalf u) rfl)
    let F : (RadialParameter × E.source) → OuterRadius × UnitAddCircle :=
      Prod.map shiftRadius (Subtype.val ∘ E.toHomeomorphSourceTarget)
    have hF : IsOpenEmbedding F := shiftRadius.isOpenEmbedding.prodMap
      (E.open_target.isOpenEmbedding_subtypeVal.comp E.toHomeomorphSourceTarget.isOpenEmbedding)
    have hθ' : (F u).2 = θ := AddCircle.coe_equivIco
    have he : outerChart A q (F u) = z := by
      apply Subtype.ext
      change (outerChart A q (shiftRadius zeroParam, (F u).2)).val = z.val
      rw [hθ', outerChart_bank]
      exact hθ
    rw [← he]
    exact to_openEmbedding ((outerChart_openEmbedding A q).comp hF) hu

end Bolza.TorusTwoHoledGeomIndexedDeletedBasis

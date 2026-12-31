/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfBox
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
import all Bolza.PaperSkeleton.BersDraft.CutTopologyCoreLocal
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted

open Set Topology Model Geodesics
open ThinPartFermi (Plane)
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCoreFrontier
open CutTopologyCoreCharts CutTopologyCoreLocal CutTopologyCoreComponents CutTopologyCutCore
open CutTopologyComponentInterior
open CutMeshEqualityPantsDeletedBasis CutMeshEqualityPantsHalfBox

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

private theorem ambient_deleted (x : X.carrier) : DeletedBasisAt x := by
  let E := chartAt Plane x
  have hx : x ∈ E.source := mem_chart_source Plane x
  let p : E.source := ⟨x, hx⟩
  let q := E.toHomeomorphSourceTarget p
  have hq : DeletedBasisAt q := of_openEmbedding E.open_target.isOpenEmbedding_subtypeVal
    (plane_deleted_basis q.val)
  have hp : DeletedBasisAt p := of_openEmbedding E.toHomeomorphSourceTarget.isOpenEmbedding hq
  exact to_openEmbedding E.open_source.isOpenEmbedding_subtypeVal hp

abbrev RadialParameter := Ico (0 : ℝ) 1

private def radialHomeomorph (b : Bool) : RadialParameter ≃ₜ signedInterval b := by
  cases b
  · let E := (Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.neg ℝ)
    apply E.subtype
    intro x
    change (0 ≤ x ∧ x < 1) ↔ -2 < -(1 + x) ∧ -(1 + x) ≤ -1
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · apply (Homeomorph.addLeft (1 : ℝ)).subtype
    intro x
    change (0 ≤ x ∧ x < 1) ↔ 1 ≤ 1 + x ∧ 1 + x < 2
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private def zeroParam : RadialParameter := ⟨0, le_rfl, zero_lt_one⟩

private theorem radialHomeomorph_zero (b : Bool) :
    (radialHomeomorph b zeroParam).val = (signedRadius b).val := by
  cases b
  · change -(1 + 0 : ℝ) = -1
    norm_num
  · change (1 + 0 : ℝ) = 1
    norm_num

private def boxIntoHalf {J : Set ℝ} (p : RadialParameter × J) : HalfPlane :=
  ⟨(p.1.val, p.2.val), p.1.property.1⟩

private theorem boxIntoHalf_open {J : Set ℝ} (hJ : IsOpen J) :
    IsOpenEmbedding (boxIntoHalf (J := J)) := by
  refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : HalfPlane → Plane))
    IsEmbedding.subtypeVal).mp (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal), ?_⟩
  have he : range (boxIntoHalf (J := J)) =
      {p : HalfPlane | p.val.1 < 1 ∧ p.val.2 ∈ J} := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.1.property.2, z.2.property⟩
    · rintro ⟨hp, hq⟩
      exact ⟨(⟨p.val.1, p.property, hp⟩, ⟨p.val.2, hq⟩), Subtype.ext rfl⟩
  rw [he]
  exact (isOpen_lt continuous_subtypeVal.fst continuous_const).inter
    (hJ.preimage continuous_subtypeVal.snd)

private theorem boundary_deleted_in_core (x : truncatedCore A)
    (hx : x.val ∉ interior (truncatedCore A)) : DeletedBasisAt x := by
  have hxF : x.val ∈ frontier (truncatedCore A) := ⟨subset_closure x.property, hx⟩
  rw [truncatedCore_frontier] at hxF
  obtain ⟨⟨i, b⟩, θ, hθ⟩ := mem_iUnion.mp hxF
  let L := AddCircle.equivIco (1 : ℝ) 0 θ
  let s := L.val
  have hsθ : (s : UnitAddCircle) = θ := AddCircle.coe_equivIco
  let E := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (s - 1 / 2)
  have hs : s ∈ E.source := by
    change s - 1 / 2 < s ∧ s < (s - 1 / 2) + 1
    constructor <;> linarith
  let u : RadialParameter × E.source := (zeroParam, ⟨s, hs⟩)
  have hu : DeletedBasisAt u :=
    of_openEmbedding (boxIntoHalf_open E.open_source)
      (halfPlane_boundary_deleted_basis (boxIntoHalf u) rfl)
  let F : (RadialParameter × E.source) → (signedInterval b × UnitAddCircle) :=
    Prod.map (radialHomeomorph b) (Subtype.val ∘ E.toHomeomorphSourceTarget)
  have hF : IsOpenEmbedding F := (radialHomeomorph b).isOpenEmbedding.prodMap
    (E.open_target.isOpenEmbedding_subtypeVal.comp E.toHomeomorphSourceTarget.isOpenEmbedding)
  have hmap : signedChart A i b (F u) = x := by
    apply Subtype.ext
    change (signedChart A i b ((F u).1, (F u).2)).val = x.val
    have hv : (F u).1.val = (signedRadius b).val := radialHomeomorph_zero b
    have hθ' : (F u).2 = θ := hsθ
    rw [signedChart_at_boundary A i b (F u).1 (F u).2 hv, hθ']
    exact hθ
  rw [← hmap]
  exact to_openEmbedding ((signedChart_openEmbedding A i b).comp hF) hu

theorem core_deleted_basis (x : truncatedCore A) : DeletedBasisAt x := by
  by_cases hx : x.val ∈ interior (truncatedCore A)
  · let p : interior (truncatedCore A) := ⟨x.val, hx⟩
    have hp : DeletedBasisAt p := of_openEmbedding isOpen_interior.isOpenEmbedding_subtypeVal
      (ambient_deleted x.val)
    have he : interiorInCore A p = x := Subtype.ext rfl
    rw [← he]
    exact to_openEmbedding (interiorInCore_openEmbedding A) hp
  · exact boundary_deleted_in_core x hx

private def pieceInCore {C : CutCore A} {k : Fin C.count} (p : C.piece k) :
    truncatedCore A := ⟨p.val, coreComponent_subset A (C.label k) p.property⟩

private theorem pieceInCore_open {C : CutCore A} {k : Fin C.count} :
    IsOpenEmbedding (pieceInCore (C := C) (k := k)) := by
  letI coreLocal : LocallyConnectedSpace (truncatedCore A) := truncatedCore_locallyConnected A
  refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : truncatedCore A → X.carrier))
    IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal, ?_⟩
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (C.label k)
  have he : range (pieceInCore (C := C) (k := k)) = connectedComponent z := by
    rw [← connectedComponents_preimage_singleton, hz]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨_, hp⟩ := (mem_coreComponent_iff A (C.label k) p.val).mp p.property
      exact mem_singleton_iff.mpr hp
    · intro hx
      have hp : x.val ∈ C.piece k :=
        (mem_coreComponent_iff A (C.label k) x.val).mpr ⟨x.property, mem_singleton_iff.mp hx⟩
      exact ⟨⟨x.val, hp⟩, Subtype.ext rfl⟩
  rw [he]
  exact isOpen_connectedComponent

theorem piece_deleted_basis (C : CutCore A) (k : Fin C.count) (p : C.piece k) :
    DeletedBasisAt p :=
  of_openEmbedding pieceInCore_open (core_deleted_basis (pieceInCore p))

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted

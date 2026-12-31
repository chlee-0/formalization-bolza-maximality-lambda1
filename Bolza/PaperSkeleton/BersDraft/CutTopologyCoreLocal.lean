/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreCharts
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCoreLocal

open Set Topology Filter Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCoreCharts CutTopologyCoreFrontier

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private theorem connected_open_image {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    [LocallyConnectedSpace α] {f : α → β} (hf : IsOpenEmbedding f) (x : α)
    (U : Set β) (hU : U ∈ 𝓝 (f x)) :
    ∃ V : Set β, V ⊆ U ∧ IsOpen V ∧ f x ∈ V ∧ IsConnected V := by
  have hpre : f ⁻¹' U ∈ 𝓝 x := hf.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨W, hWU, hW, hxW, hcon⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace α) x (f ⁻¹' U) hpre
  exact ⟨f '' W, image_subset_iff.mpr hWU, hf.isOpenMap _ hW,
    mem_image_of_mem f hxW, hcon.image f hf.continuous.continuousOn⟩

private def interiorInCore (A : CuffCollars c) (x : interior (truncatedCore A)) : truncatedCore A :=
  ⟨x.val, interior_subset x.property⟩

private theorem interiorInCore_openEmbedding (A : CuffCollars c) :
    IsOpenEmbedding (interiorInCore A) := by
  refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : truncatedCore A → X.carrier))
    IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal, ?_⟩
  have hrange : range (interiorInCore A) =
      (Subtype.val : truncatedCore A → X.carrier) ⁻¹' interior (truncatedCore A) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      change x.val ∈ interior (truncatedCore A)
      have he : y.val = x.val := congrArg (fun z : truncatedCore A => z.val) hy
      rw [← he]
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  rw [hrange]
  exact isOpen_interior.preimage continuous_subtypeVal

private theorem signed_interval_convex (b : Bool) : Convex ℝ (signedInterval b) := by
  cases b
  · exact convex_Ioc _ _
  · exact convex_Ico _ _

private theorem circle_locallyConnected : LocallyConnectedSpace UnitAddCircle := by
  have hq : IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.isQuotientMap.isCoinducing.locallyConnectedSpace

private theorem boundary_mem_signed_interval (b : Bool) :
    (signedRadius b).val ∈ signedInterval b := by
  cases b <;> norm_num [signedRadius, signedInterval, mem_Ico, mem_Ioc]

theorem truncatedCore_locallyConnected (A : CuffCollars c) :
    LocallyConnectedSpace (truncatedCore A) := by
  letI surfaceLocal : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace ThinPartFermi.Plane X.carrier
  letI circleLocal : LocallyConnectedSpace UnitAddCircle := circle_locallyConnected
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  by_cases hx : x.val ∈ interior (truncatedCore A)
  · letI interiorLocal : LocallyConnectedSpace (interior (truncatedCore A)) :=
      isOpen_interior.locallyConnectedSpace
    exact connected_open_image (interiorInCore_openEmbedding A) ⟨x.val, hx⟩ U hU
  · have hfront : x.val ∈ frontier (truncatedCore A) := ⟨subset_closure x.property, hx⟩
    rw [truncatedCore_frontier] at hfront
    obtain ⟨⟨i, b⟩, θ, hθ⟩ := mem_iUnion.mp hfront
    letI intervalPaths : LocallyPathConnectedSpace (signedInterval b) :=
      (signed_interval_convex b).locallyPathConnectedSpace
    let p : signedInterval b × UnitAddCircle :=
      (⟨(signedRadius b).val, boundary_mem_signed_interval b⟩, θ)
    have hp : signedChart A i b p = x := by
      apply Subtype.ext
      exact (signedChart_at_boundary A i b p.1 θ rfl).trans hθ
    rw [← hp] at hU ⊢
    exact connected_open_image (signedChart_openEmbedding A i b) p U hU

theorem finite_coreComponents (A : CuffCollars c) : Finite (ConnectedComponents (truncatedCore A)) := by
  letI coreCompact : CompactSpace (truncatedCore A) :=
    isCompact_iff_compactSpace.mp (truncatedCore_compact A)
  letI coreLocal : LocallyConnectedSpace (truncatedCore A) := truncatedCore_locallyConnected A
  infer_instance

end Bolza.PaperSkeleton.BersDraft.CutTopologyCoreLocal

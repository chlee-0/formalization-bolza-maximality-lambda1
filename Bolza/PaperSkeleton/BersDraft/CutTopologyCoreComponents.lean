/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreLocal
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCoreComponents

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- A core component, viewed as a subset of the uncut surface. -/
def coreComponent (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A)) : Set X.carrier :=
  Subtype.val '' ((ConnectedComponents.mk : truncatedCore A → _) ⁻¹' {k})

theorem mem_coreComponent_iff (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A))
    (x : X.carrier) : x ∈ coreComponent A k ↔
    ∃ hx : x ∈ truncatedCore A, ConnectedComponents.mk (⟨x, hx⟩ : truncatedCore A) = k := by
  constructor
  · rintro ⟨⟨_, hx⟩, hk, rfl⟩
    exact ⟨hx, hk⟩
  · rintro ⟨hx, hk⟩
    exact ⟨⟨x, hx⟩, hk, rfl⟩

theorem coreComponent_connected (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A)) :
    IsConnected (coreComponent A k) := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
  rw [coreComponent, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn

theorem coreComponent_compact (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A)) :
    IsCompact (coreComponent A k) := by
  letI coreCompact : CompactSpace (truncatedCore A) :=
    isCompact_iff_compactSpace.mp (truncatedCore_compact A)
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe k
  rw [coreComponent, connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

theorem coreComponent_union (A : CuffCollars c) :
    (⋃ k, coreComponent A k) = truncatedCore A := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨hx', _⟩ := (mem_coreComponent_iff A k x).mp hk
    exact hx'
  · intro hx
    refine mem_iUnion.mpr ⟨ConnectedComponents.mk (⟨x, hx⟩ : truncatedCore A), ?_⟩
    exact (mem_coreComponent_iff A _ x).mpr ⟨hx, rfl⟩

theorem coreComponent_pairwise_disjoint (A : CuffCollars c) :
    Pairwise (fun k j => Disjoint (coreComponent A k) (coreComponent A j)) := by
  intro k j hkj
  apply Set.disjoint_left.mpr
  intro x hk hj
  obtain ⟨hxk, hk'⟩ := (mem_coreComponent_iff A k x).mp hk
  obtain ⟨hxj, hj'⟩ := (mem_coreComponent_iff A j x).mp hj
  exact hkj (hk'.symm.trans hj')

private def boundaryInCore (A : CuffCollars c) (q : Fin 3 × Bool) (θ : UnitAddCircle) :
    truncatedCore A :=
  ⟨boundaryMap A q θ, boundary_subset_core A q (mem_range_self θ)⟩

private theorem boundaryInCore_continuous (A : CuffCollars c) (q : Fin 3 × Bool) :
    Continuous (boundaryInCore A q) :=
  ((ambientChart_openEmbedding A q.1).continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The signed boundary circle is assigned to the component of its zero-angle point. -/
@[no_expose] def incident (A : CuffCollars c) (q : Fin 3 × Bool) : ConnectedComponents (truncatedCore A) :=
  ConnectedComponents.mk (boundaryInCore A q 0)

theorem boundary_subset_coreComponent (A : CuffCollars c) (q : Fin 3 × Bool) :
    boundary A q ⊆ coreComponent A (incident A q) := by
  have hsub : range (boundaryInCore A q) ⊆ connectedComponent (boundaryInCore A q 0) :=
    (isConnected_range (boundaryInCore_continuous A q)).isPreconnected.subset_connectedComponent
      (mem_range_self 0)
  rintro _ ⟨θ, rfl⟩
  have hz := ConnectedComponents.coe_eq_coe'.mpr (hsub (mem_range_self θ))
  exact ⟨boundaryInCore A q θ, hz, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCoreComponents

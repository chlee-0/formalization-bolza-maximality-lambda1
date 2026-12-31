/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreComponents
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCorePush

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyComponentInterior

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCoreLocal CutTopologyCoreComponents CutTopologyCorePush

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

theorem coreComponent_subset (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A)) :
    coreComponent A k ⊆ truncatedCore A := by
  intro x hx
  obtain ⟨hcore, _⟩ := (mem_coreComponent_iff A k x).mp hx
  exact hcore

private theorem coreComponent_eq_componentIn (A : CuffCollars c)
    (k : ConnectedComponents (truncatedCore A)) {x : X.carrier} (hx : x ∈ coreComponent A k) :
    coreComponent A k = connectedComponentIn (truncatedCore A) x := by
  obtain ⟨hcore, hk⟩ := (mem_coreComponent_iff A k x).mp hx
  rw [← hk, coreComponent, connectedComponents_preimage_singleton, connectedComponentIn_eq_image hcore]

private theorem exists_componentPushSegment (A : CuffCollars c)
    (k : ConnectedComponents (truncatedCore A)) (x : coreComponent A k) :
    ∃ S : Set X.carrier, IsConnected S ∧ x.val ∈ S ∧
      corePush A ⟨x.val, coreComponent_subset A k x.property⟩ ∈ S ∧ S ⊆ coreComponent A k ∧
      (x.val ∈ interior (truncatedCore A) → S ⊆ interior (truncatedCore A)) := by
  obtain ⟨S, hS, hstart, hend, hcore, hint⟩ :=
    exists_corePushSegment A ⟨x.val, coreComponent_subset A k x.property⟩
  refine ⟨S, hS, hstart, hend, ?_, hint⟩
  rw [coreComponent_eq_componentIn A k x.property]
  exact hS.isPreconnected.subset_connectedComponentIn hstart hcore

private def pushed (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A))
    (x : coreComponent A k) : X.carrier :=
  corePush A ⟨x.val, coreComponent_subset A k x.property⟩

private theorem pushed_range_connected (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A)) :
    IsConnected (range (pushed A k)) := by
  letI componentConnected : ConnectedSpace (coreComponent A k) :=
    isConnected_iff_connectedSpace.mp (coreComponent_connected A k)
  exact isConnected_range ((corePush_continuous A).comp (continuous_subtypeVal.subtype_mk _))

private theorem pushed_range_subset (A : CuffCollars c) (k : ConnectedComponents (truncatedCore A)) :
    range (pushed A k) ⊆ coreComponent A k ∩ interior (truncatedCore A) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨S, _, _, hend, hS, _⟩ := exists_componentPushSegment A k x
  exact ⟨hS hend, corePush_mem_interior A ⟨x.val, coreComponent_subset A k x.property⟩⟩

/-- The radial paths connect every interior point to the connected pushed image. -/
theorem coreComponent_interior_connected (A : CuffCollars c)
    (k : ConnectedComponents (truncatedCore A)) :
    IsConnected (coreComponent A k ∩ interior (truncatedCore A)) := by
  let F := range (pushed A k)
  have hF : IsConnected F := pushed_range_connected A k
  have hsub := pushed_range_subset A k
  refine ⟨hF.nonempty.mono hsub, isPreconnected_of_forall_pair ?_⟩
  intro x hx y hy
  obtain ⟨S, hS, hxS, hfx, hScomp, hSint⟩ := exists_componentPushSegment A k ⟨x, hx.1⟩
  obtain ⟨T, hT, hyT, hfy, hTcomp, hTint⟩ := exists_componentPushSegment A k ⟨y, hy.1⟩
  have hxF : pushed A k ⟨x, hx.1⟩ ∈ F := mem_range_self _
  have hyF : pushed A k ⟨y, hy.1⟩ ∈ F := mem_range_self _
  have hSF : IsConnected (S ∪ F) := IsConnected.union ⟨_, hfx, hxF⟩ hS hF
  have hSFT : IsConnected (S ∪ F ∪ T) := IsConnected.union ⟨_, Or.inr hyF, hfy⟩ hSF hT
  exact ⟨S ∪ F ∪ T,
    union_subset (union_subset (subset_inter hScomp (hSint hx.2)) hsub)
      (subset_inter hTcomp (hTint hy.2)), Or.inl (Or.inl hxS), Or.inr hyT, hSFT.isPreconnected⟩

theorem coreComponent_interior_open (A : CuffCollars c)
    (k : ConnectedComponents (truncatedCore A)) :
    IsOpen (coreComponent A k ∩ interior (truncatedCore A)) := by
  letI coreLocal : LocallyConnectedSpace (truncatedCore A) := truncatedCore_locallyConnected A
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe k
  have hpre : (Subtype.val : truncatedCore A → X.carrier) ⁻¹' coreComponent A (ConnectedComponents.mk z) =
      connectedComponent z := by
    rw [coreComponent, preimage_image_eq _ Subtype.val_injective, connectedComponents_preimage_singleton]
  have hopen : IsOpen ((Subtype.val : truncatedCore A → X.carrier) ⁻¹'
      coreComponent A (ConnectedComponents.mk z)) := by
    rw [hpre]
    exact isOpen_connectedComponent
  obtain ⟨V, hV, he⟩ := IsInducing.subtypeVal.isOpen_iff.mp hopen
  have hEq : coreComponent A (ConnectedComponents.mk z) ∩ interior (truncatedCore A) =
      V ∩ interior (truncatedCore A) := by
    ext x
    constructor
    · rintro ⟨hx, hxi⟩
      let y : truncatedCore A := ⟨x, interior_subset hxi⟩
      have hy : y ∈ (Subtype.val : truncatedCore A → X.carrier) ⁻¹'
          coreComponent A (ConnectedComponents.mk z) := hx
      rw [← he] at hy
      exact ⟨hy, hxi⟩
    · rintro ⟨hx, hxi⟩
      let y : truncatedCore A := ⟨x, interior_subset hxi⟩
      have hy : y ∈ (Subtype.val : truncatedCore A → X.carrier) ⁻¹' V := hx
      rw [he] at hy
      exact ⟨hy, hxi⟩
  rw [hEq]
  exact hV.inter isOpen_interior

end Bolza.PaperSkeleton.BersDraft.CutTopologyComponentInterior

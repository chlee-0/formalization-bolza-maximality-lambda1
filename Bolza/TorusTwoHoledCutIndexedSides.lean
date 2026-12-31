/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedHalfTubes
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreLocal
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedSides

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- Components of the actual open complement, viewed in the original surface. -/
abbrev SideIndex (A : Collars c) := ConnectedComponents (clearAt A 0)

def side (A : Collars c) (k : SideIndex A) : Set X.carrier :=
  Subtype.val '' ((ConnectedComponents.mk : clearAt A 0 → _) ⁻¹' {k})

theorem mem_side_iff (A : Collars c) (k : SideIndex A) (x : X.carrier) :
    x ∈ side A k ↔
      ∃ hx : x ∈ clearAt A 0, ConnectedComponents.mk (⟨x, hx⟩ : clearAt A 0) = k := by
  constructor
  · rintro ⟨⟨_, hx⟩, hk, rfl⟩
    exact ⟨hx, hk⟩
  · rintro ⟨hx, hk⟩
    exact ⟨⟨x, hx⟩, hk, rfl⟩

theorem side_open (A : Collars c) (k : SideIndex A) : IsOpen (side A k) := by
  letI surfaceLocal : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace ThinPartFermi.Plane X.carrier
  have hopen := clearAt_open A (by norm_num : (0 : ℝ) < 2)
  letI complementLocal : LocallyConnectedSpace (clearAt A 0) :=
    hopen.locallyConnectedSpace
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe k
  rw [side, connectedComponents_preimage_singleton]
  exact hopen.isOpenMap_subtypeVal _ isOpen_connectedComponent

theorem side_connected (A : Collars c) (k : SideIndex A) : IsConnected (side A k) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe k
  rw [side, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn

theorem side_disjoint (A : Collars c) :
    Pairwise (fun k j : SideIndex A => Disjoint (side A k) (side A j)) := by
  intro k j hkj
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, hk⟩ := (mem_side_iff A k x).mp hx
  obtain ⟨_, hj⟩ := (mem_side_iff A j x).mp hy
  exact hkj (hk.symm.trans hj)

theorem side_union (A : Collars c) : (⋃ k, side A k) = clearAt A 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact ((mem_side_iff A k x).mp hk).choose
  · intro hx
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk (⟨x, hx⟩ : clearAt A 0),
      (mem_side_iff A _ x).mpr ⟨hx, rfl⟩⟩

/-- Closure can only add points on the removed cuffs. -/
theorem side_closed_in_clear (A : Collars c) (k : SideIndex A) :
    closure (side A k) ∩ clearAt A 0 ⊆ side A k := by
  rintro x ⟨hx, hclear⟩
  rw [← side_union A] at hclear
  obtain ⟨j, hj⟩ := mem_iUnion.mp hclear
  by_cases hkj : k = j
  · exact hkj.symm ▸ hj
  · obtain ⟨y, hy⟩ := mem_closure_iff.mp hx (side A j) (side_open A j) hj
    exact (Set.disjoint_left.mp (side_disjoint A hkj) hy.2 hy.1).elim

private def halfInClear (A : Collars c) (q : Fin n × Bool) (p : Ioo (0 : ℝ) 2 × UnitAddCircle) :
    clearAt A 0 :=
  ⟨halfMap A le_rfl q p, (halfMap_mem_clearAt A le_rfl q p).mpr p.1.property.1⟩

private def baseHalf : Ioo (0 : ℝ) 2 × UnitAddCircle :=
  (⟨1, by norm_num⟩, 0)

/-- Label a signed bank by the component of its open half-tube. -/
@[no_expose] def owner (A : Collars c) (q : Fin n × Bool) : SideIndex A :=
  ConnectedComponents.mk (halfInClear A q baseHalf)

theorem halfMap_mem_side (A : Collars c) (q : Fin n × Bool)
    (p : Ioo (0 : ℝ) 2 × UnitAddCircle) : halfMap A le_rfl q p ∈ side A (owner A q) := by
  letI intervalConnected : ConnectedSpace (Ioo (0 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num : (0 : ℝ) < 2))
  have hc : Continuous (halfInClear A q) :=
    (halfMap_openEmbedding A le_rfl q).continuous.subtype_mk _
  have hsub : range (halfInClear A q) ⊆ connectedComponent (halfInClear A q baseHalf) :=
    (isConnected_range hc).isPreconnected.subset_connectedComponent (mem_range_self _)
  have he := ConnectedComponents.coe_eq_coe'.mpr (hsub (mem_range_self p))
  exact ⟨halfInClear A q p, he, rfl⟩

theorem bank_mem_side (A : Collars c) (q : Fin n × Bool) : bank A q ⊆ side A (owner A q) := by
  rintro _ ⟨θ, rfl⟩
  let p : Ioo (0 : ℝ) 2 × UnitAddCircle := (⟨1, by norm_num⟩, θ)
  have he : halfMap A le_rfl q p = ambientChart A q.1 (signedRadius q.2, θ) := by
    rcases q with ⟨i, b⟩
    cases b <;> rfl
  change ambientChart A q.1 (signedRadius q.2, θ) ∈ side A (owner A q)
  rw [← he]
  exact halfMap_mem_side A q p

end Bolza.TorusTwoHoledCutIndexedSides

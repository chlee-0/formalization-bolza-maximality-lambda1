/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshCoreDensity

open Set Topology Model Geodesics
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCoreFrontier CutTopologyCollarRegions

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private theorem signedRadius_mem_closure (b : Bool) :
    signedRadius b ∈ closure {r : Radial | 1 < |r.val|} := by
  have h := (isOpen_Ioo.isOpenEmbedding_subtypeVal :
    IsOpenEmbedding (Subtype.val : Radial → ℝ))
  cases b
  · have hb : signedRadius false ∈
        closure ((Subtype.val : Radial → ℝ) ⁻¹' Ioo (-2 : ℝ) (-1)) := by
      rw [← h.isOpenMap.preimage_closure_eq_closure_preimage h.continuous,
        closure_Ioo (by norm_num : (-2 : ℝ) ≠ -1)]
      change (signedRadius false).val ∈ Icc (-2 : ℝ) (-1)
      norm_num [signedRadius, mem_Icc]
    apply closure_mono ?_ hb
    intro r hr
    change r.val ∈ Ioo (-2 : ℝ) (-1) at hr
    change 1 < |r.val|
    have hrneg : r.val < 0 := by linarith [hr.2]
    rw [abs_of_neg hrneg]
    linarith [hr.2]
  · have hb : signedRadius true ∈
        closure ((Subtype.val : Radial → ℝ) ⁻¹' Ioo (1 : ℝ) 2) := by
      rw [← h.isOpenMap.preimage_closure_eq_closure_preimage h.continuous,
        closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
      change (signedRadius true).val ∈ Icc (1 : ℝ) 2
      norm_num [signedRadius, mem_Icc]
    apply closure_mono ?_ hb
    intro r hr
    change r.val ∈ Ioo (1 : ℝ) 2 at hr
    change 1 < |r.val|
    rw [abs_of_pos (zero_lt_one.trans hr.1)]
    exact hr.1

private theorem signed_boundary_mem_closure (D : CuffCollars c) (i : Fin 3) (b : Bool)
    (θ : UnitAddCircle) : boundaryMap D (i, b) θ ∈ closure (interior (truncatedCore D)) := by
  let f (r : Radial) : X.carrier := ambientChart D i (r, θ)
  have hf : Continuous f :=
    (ambientChart_openEmbedding D i).continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : f '' {r : Radial | 1 < |r.val|} ⊆ interior (truncatedCore D) := by
    rintro _ ⟨r, hr, rfl⟩
    rw [← clearAt_one D]
    exact (chart_mem_clearAt_iff D 1 i (r, θ)).mpr hr
  change f (signedRadius b) ∈ closure (interior (truncatedCore D))
  exact closure_mono hsub (image_closure_subset_closure_image hf
    (mem_image_of_mem f (signedRadius_mem_closure b)))

/-- The compact truncation is the closure of its interior. At a boundary
point, vary the radial coordinate into the retained half of its tube. -/
theorem closure_coreInterior (D : CuffCollars c) :
    closure (interior (truncatedCore D)) = truncatedCore D := by
  refine le_antisymm (closure_minimal interior_subset (truncatedCore_compact D).isClosed) ?_
  intro y hy
  by_cases hi : y ∈ interior (truncatedCore D)
  · exact subset_closure hi
  · have hfront : y ∈ frontier (truncatedCore D) := ⟨subset_closure hy, hi⟩
    rw [truncatedCore_frontier] at hfront
    obtain ⟨⟨i, b⟩, θ, rfl⟩ := mem_iUnion.mp hfront
    exact signed_boundary_mem_closure D i b θ

end Bolza.PaperSkeleton.BersDraft.CutMeshCoreDensity

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Bolza.TorusSideHandleCompactPasting
import Mathlib.Topology.TietzeExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFaceExtension

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization

/-- Compatible real values on the three closed edges extend across the
standard triangular face. The prescribed side parametrizations are retained. -/
theorem exists_extend_real_sides (g : Fin 3 → C(EdgeDomain, ℝ))
    (hglue : ∀ i j s t, StdSimplex.map (sideCorner i) s = StdSimplex.map (sideCorner j) t →
      g i s = g j t) :
    ∃ G : C(FaceDomain, ℝ), ∀ i t, G (StdSimplex.map (sideCorner i) t) = g i t := by
  let E := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)
  letI faceT2 : T2Space FaceDomain := E.t2Space
  letI faceNormal : NormalSpace FaceDomain := (E.continuous.isClosedEmbedding E.injective).normalSpace
  let D : Set FaceDomain := ⋃ i : Fin 3, range (StdSimplex.map (R := ℝ) (sideCorner i))
  have hD : IsClosed D := (isCompact_iUnion fun i : Fin 3 =>
    isCompact_range (StdSimplex.continuous_map (R := ℝ) (sideCorner i))).isClosed
  let side (i : Fin 3) : C(EdgeDomain, D) :=
    ⟨fun t => ⟨StdSimplex.map (sideCorner i) t, mem_iUnion.mpr ⟨i, mem_range_self t⟩⟩,
      (StdSimplex.continuous_map (R := ℝ) (sideCorner i)).subtype_mk _⟩
  have hcover (z : D) : ∃ i t, side i t = z := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    obtain ⟨t, ht⟩ := hi
    exact ⟨i, t, Subtype.ext ht⟩
  obtain ⟨F, hF⟩ := TorusSideHandleCompactPasting.exists_paste side g hcover
    (fun i j s t he => hglue i j s t (congrArg Subtype.val he))
  obtain ⟨G, hG⟩ := F.exists_restrict_eq hD
  refine ⟨G, fun i t => ?_⟩
  have hr : G (StdSimplex.map (sideCorner i) t) = F (side i t) :=
    congrArg (fun H : C(D, ℝ) => H (side i t)) hG
  exact hr.trans (hF i t)

end Bolza.TorusSideHandleFaceExtension

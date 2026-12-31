/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.PlaneSeparation.Inside

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsHulls

open Set Topology TauCeti

/-- The exterior region has compact complement. A disjoint nonempty
open region supplies an interior point of that complement. -/
theorem filledHull_eq_compl_of_exterior {C V U : Set ℂ}
    (hC : IsJordanCurve C) (hfrontier : frontier V = C)
    (hcompact : IsCompact Vᶜ) (hU : IsOpen U) (hne : U.Nonempty)
    (hdisj : Disjoint V U) : filledHull C = Vᶜ := by
  have hfront : frontier Vᶜ = C := (frontier_compl V).trans hfrontier
  have hi : U ⊆ interior Vᶜ := interior_maximal
    (fun _ hu hv => disjoint_left.mp hdisj hv hu) hU
  have hJ : IsJordanCurve (frontier Vᶜ) := hfront.symm ▸ hC
  exact (congrArg filledHull hfront.symm).trans (hJ.filledHull_frontier_eq hcompact (hne.mono hi))

/-- A bounded open complementary region with Jordan frontier closes up
to the filled hull of that frontier. -/
theorem filledHull_eq_closure_of_hole {C U : Set ℂ}
    (hC : IsJordanCurve C) (hfrontier : frontier U = C)
    (hopen : IsOpen U) (hbounded : Bornology.IsBounded U) : filledHull C = closure U := by
  have hJ : IsJordanCurve (frontier U) := hfrontier.symm ▸ hC
  have hU := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hopen hbounded
  rw [hfrontier] at hU
  rw [hU, hC.closure_filledHull_sdiff]

theorem disjoint_closures_of_frontiers {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfront : Disjoint (frontier U) (frontier V)) : Disjoint (closure U) (closure V) := by
  rw [closure_eq_self_union_frontier, closure_eq_self_union_frontier]
  apply disjoint_left.mpr
  rintro p (hu | hu) (hv | hv)
  · exact disjoint_left.mp hdisj hu hv
  · exact disjoint_left.mp (Disjoint.frontier_right hU hdisj) hu hv
  · exact disjoint_left.mp (Disjoint.frontier_left hV hdisj) hu hv
  · exact disjoint_left.mp hfront hu hv

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsHulls

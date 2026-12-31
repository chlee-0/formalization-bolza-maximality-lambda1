/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarEnds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsModelBoundary

open Set Metric
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open PaperSkeleton.MetricPants.PlanarEnds (gap interior_iff)
open ThetaFamily.DoublePlanarCollar (cuffRadius)

private theorem gap_nonneg (p : pantsRegion) (i : Fin 3) : 0 ≤ gap i p.val := by
  have hp : ‖p.val‖ ≤ 3 ∧ (1 / 2 : ℝ) ≤ ‖p.val - (1, 0)‖ ∧
      (1 / 2 : ℝ) ≤ ‖p.val - (-1, 0)‖ := p.property
  fin_cases i <;> norm_num [gap, ThetaFamily.DoublePlanarCollar.center] <;>
    linarith [hp.1, hp.2.1, hp.2.2]

theorem gap_zero_iff_model_cuff (p : Plane) (i : Fin 3) :
    gap i p = 0 ↔ p ∈ sphere (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i) := by
  rw [mem_sphere, dist_eq_norm]
  fin_cases i <;> norm_num [gap, ThetaFamily.DoublePlanarCollar.center, cuffRadius] <;>
    constructor <;> intro h <;> linarith

/-- The labels on the compact planar model designate exactly the three
boundary components that must survive the forest sewing. -/
theorem not_mem_interior_iff_model_cuff (p : pantsRegion) :
    p.val ∉ interior pantsRegion ↔
      ∃ i : Fin 3, p.val ∈ sphere (ThetaFamily.DoublePlanarCollar.center i) (cuffRadius i) := by
  rw [interior_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, (gap_zero_iff_model_cuff p.val i).mp ?_⟩
    exact le_antisymm (le_of_not_gt hi) (gap_nonneg p i)
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [(gap_zero_iff_model_cuff p.val i).mpr hi]
    exact lt_irrefl 0

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsModelBoundary

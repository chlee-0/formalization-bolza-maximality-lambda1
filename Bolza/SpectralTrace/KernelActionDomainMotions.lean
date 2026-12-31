/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! A bounded cell supplies a finite window for each cutoff ball. -/

set_option autoImplicit false

namespace Bolza.SpectralTrace.KernelActionDomainMotions

open Metric Set

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
  [MulAction Γ X] [ProperlyDiscontinuousSMul Γ X]

/-- Use the ball containing the cell as the compact source of the motions. -/
theorem finite_cell_motions (F : Set X) (o : X) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : X) (R : ℝ) :
    {γ : Γ | ∃ w ∈ F, dist z (γ • w) ≤ R}.Finite := by
  apply (finite_disjoint_inter_image (Γ := Γ) (K := closedBall o B)
    (L := closedBall z R) (isCompact_closedBall o B) (isCompact_closedBall z R)).subset
  rintro γ ⟨w, hw, hdist⟩
  exact ⟨γ • w, ⟨w, mem_closedBall.mpr ((dist_comm w o).trans_le (hbounded w hw)), rfl⟩,
    mem_closedBall.mpr ((dist_comm (γ • w) z).trans_le hdist)⟩

/-- A single finite set works at every point of the cell. -/
theorem exists_cell_window (F : Set X) (o : X) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : X) (R : ℝ) :
    ∃ s : Finset Γ, ∀ w ∈ F, ∀ γ ∉ s, γ • w ∉ closedBall z R := by
  classical
  have hfinite := finite_cell_motions (Γ := Γ) F o B hbounded z R
  refine ⟨hfinite.toFinset, ?_⟩
  intro w hw γ hγ hball
  exact hγ (hfinite.mem_toFinset.mpr
    ⟨w, hw, (dist_comm z (γ • w)).trans_le (mem_closedBall.mp hball)⟩)

end Bolza.SpectralTrace.KernelActionDomainMotions

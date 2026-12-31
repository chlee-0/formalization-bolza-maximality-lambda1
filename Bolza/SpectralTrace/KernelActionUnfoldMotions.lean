/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CurveTopology
import Bolza.Q1BDeckActionInstances.Proper
import Bolza.ThinPartNativeDirichlet

/-! Compact-pair transporters for the native Bolza cell. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.KernelActionUnfoldMotions

open Metric Set
open scoped UpperHalfPlane
open ThinPartAmbientCharts (action)
open ThinPartNativeDirichlet (cell cell_compact)

/-- The closed native cell and the cutoff ball form a compact pair for the deck action. -/
theorem finite_cell_motions (G : WPNativeBolzaEvaluation.Geometry) (x z : ℍ) (R : ℝ) :
    letI := action G.group
    {γ : G.group | ∃ w ∈ cell G.group x, dist z (γ • w) ≤ R}.Finite := by
  letI := action G.group
  letI := Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul G
  letI := CurveTopology.compact_space
  letI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) := G.quotient.symm.compactSpace
  have hcompact := cell_compact G.group x
  apply (finite_disjoint_inter_image (Γ := G.group) (K := cell G.group x)
    (L := closedBall z R) hcompact (isCompact_closedBall z R)).subset
  rintro γ ⟨w, hw, hdist⟩
  exact ⟨γ • w, ⟨w, hw, rfl⟩, mem_closedBall.mpr ((dist_comm (γ • w) z).trans_le hdist)⟩

/-- One finite set contains every deck motion that sends any cell point into the ball. -/
theorem exists_cell_window (G : WPNativeBolzaEvaluation.Geometry) (x z : ℍ) (R : ℝ) :
    letI := action G.group
    ∃ s : Finset G.group, ∀ w ∈ cell G.group x, ∀ γ ∉ s, γ • w ∉ closedBall z R := by
  classical
  letI := action G.group
  have hfinite := finite_cell_motions G x z R
  refine ⟨hfinite.toFinset, ?_⟩
  intro w hw γ hγ hball
  exact hγ (hfinite.mem_toFinset.mpr
    ⟨w, hw, (dist_comm z (γ • w)).trans_le (mem_closedBall.mp hball)⟩)

end Bolza.SpectralTrace.KernelActionUnfoldMotions

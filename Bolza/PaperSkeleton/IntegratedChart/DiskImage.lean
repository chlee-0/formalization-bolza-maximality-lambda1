/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IntegratedChart.Centre
public import Bolza.PaperSkeleton.IntegratedChart.Degree
public import Mathlib.Topology.Path

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.DiskImage

open Topology Set TauCeti Relative Centre Degree
open scoped unitInterval

/-- A path avoiding the boundary image preserves the nonzero mod two degree
at the central value and therefore ends at an interior preimage. -/
theorem exists_interior_preimage {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Model M] (f : C(Disk, M))
    (hUnique : f ⁻¹' ({f Relative.center} : Set M) ⊆ ({Relative.center} : Set Disk))
    (hLocal : IsLocalHomeomorphOn f ({Relative.center} : Set Disk))
    {y : M} (γ : Path (f Relative.center) y) (hAvoid : ∀ t, γ t ∉ boundaryImage f) :
    ∃ x ∈ diskInterior.{0} 6, f x = y := by
  let p : C(unitInterval, BoundaryComplement f) :=
    ⟨fun t => ⟨γ t, hAvoid t⟩, γ.continuous.subtype_mk _⟩
  have hy0 : f Relative.center ∉ boundaryImage f := by
    have h := hAvoid 0
    rwa [γ.source] at h
  let y0 : BoundaryComplement f := ⟨f Relative.center, hy0⟩
  have hp0 : p 0 = y0 := Subtype.ext γ.source
  have hstart : nonzero f (p 0) := by
    rw [hp0]
    exact relativeImage_ne_zero_at_centre f hUnique hLocal (avoids_point f y0)
  have hconst := (isLocallyConstant_nonzero f).comp_continuous p.continuous
  have hdegree : nonzero f (p 0) = nonzero f (p 1) := hconst.apply_eq_of_preconnectedSpace 0 1
  have hfinal : nonzero f (p 1) := Eq.mp hdegree hstart
  obtain ⟨x, hx⟩ := mem_range_of_nonzero f (p 1) hfinal
  have heq : f x = y := hx.trans γ.target
  refine ⟨x, ?_, heq⟩
  have hball : (diskHomeomorphClosedBall 6 x : Fin 6 → ℝ) ∈ Metric.ball 0 1 := by
    apply (diskHomeomorphClosedBall_mem_ball_iff x).2
    rintro ⟨b, hb⟩
    exact hAvoid 1 ⟨b, (congrArg f hb).trans (heq.trans γ.target.symm)⟩
  apply mem_diskInterior_iff.2
  simpa only [Metric.mem_ball, dist_zero_right] using hball

end Bolza.PaperSkeleton.IntegratedChart.DiskImage

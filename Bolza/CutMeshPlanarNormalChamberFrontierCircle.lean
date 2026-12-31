/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCircleChords
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberFrontierCircle

open Set Metric
open CutMeshPlanarNormalCircleChords

/-- The parameter circle of a compact convex chamber with interior. -/
theorem exists_frontier_circle {S : Set ℂ} (hc : IsCompact S) (hv : Convex ℝ S)
    (hn : (interior S).Nonempty) :
    ∃ f : UnitAddCircle → ℂ, Continuous f ∧ Function.Injective f ∧ range f = frontier S := by
  obtain ⟨E, _, _, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hv hn hc.isBounded
  let f := E.symm ∘ roundPoint
  have hround : range roundPoint = sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_sphere, dist_zero_right, roundPoint_norm]
    · intro hz
      have hnorm : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
      let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hnorm⟩
      let H := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
      exact ⟨H.symm c, congrArg (fun u : Circle => (u : ℂ)) (H.apply_symm_apply c)⟩
  refine ⟨f, E.symm.continuous.comp roundPoint_continuous,
    E.symm.injective.comp roundPoint_injective, ?_⟩
  rw [show range f = E.symm '' range roundPoint from range_comp E.symm roundPoint, hround, ← hf]
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [E.symm_apply_apply]
  · intro hz
    exact ⟨E z, ⟨z, hz, rfl⟩, E.symm_apply_apply z⟩

end Bolza.CutMeshPlanarNormalChamberFrontierCircle

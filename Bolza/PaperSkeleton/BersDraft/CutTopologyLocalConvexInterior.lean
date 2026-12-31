/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Bolza.ThinPartFermi
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyLocalConvexInterior

open Set Topology Metric
open ThinPartFermi (Plane)

/-- In any open coordinate ball, the local interior of a full-dimensional
convex region is preconnected and dense in the local closed region.
The assertion is usable in any ambient subtype containing the ball. -/
theorem local_convex_interior {K O : Set Plane} (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {w : Plane} {r : ℝ} (hball : ball w r ⊆ O) :
    let U := (Subtype.val : O → Plane) ⁻¹' (interior K ∩ ball w r)
    IsPreconnected U ∧ (Subtype.val : O → Plane) ⁻¹' (K ∩ ball w r) ⊆ closure U := by
  let U := (Subtype.val : O → Plane) ⁻¹' (interior K ∩ ball w r)
  have him : Subtype.val '' U = interior K ∩ ball w r :=
    image_preimage_eq_of_subset (fun p hp => ⟨⟨p, hball hp.2⟩, rfl⟩)
  refine ⟨?_, ?_⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [him]
    exact (hv.interior.inter (convex_ball w r)).isPreconnected
  · intro y hy
    apply closure_subtype.mpr
    rw [him]
    have hcl : y.val ∈ closure (interior K) := by
      rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure hy.1
    exact isOpen_ball.closure_inter ⟨hcl, hy.2⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyLocalConvexInterior

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffs
public import Bolza.PaperSkeleton.MetricPants.SignedSeamBandFeet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsIncidence

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.SeamLiftData MetricPants.SignedSeamBandFeet
open MetricPants.ProjectedSeamDisjoint (projectedSegment)
open MetricPants.PlanarCuffs MetricPants.PlanarCuffsChart
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

/-- A compressed actual seam meets a labelled Jordan frontier at
precisely the corresponding endpoint. -/
theorem compressed_seam_mem_frontier_iff (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    {f : Adjacent A b ≃ Fin 3} (H : PlanarCuffRegions T R hR e f)
    (S : SeamLift A b z) (t : unitInterval) (i : Fin 3) :
    cutChart T R hR e (projectedSegment S t) ∈ frontier (cuffHull T R hR e f i) ↔
      (t = 0 ∧ i = f (cuffLabel hz S.startAxis)) ∨ (t = 1 ∧ i = f (cuffLabel hz S.endAxis)) := by
  rw [H.signed_incidence, projectedSegment_mem_signed_iff (hz := hz)]
  have he (q : Adjacent A b) : f.symm i = q ↔ i = f q := by
    constructor
    · intro h
      rw [← f.apply_symm_apply i, h]
    · rintro rfl
      exact f.symm_apply_apply q
  simp only [he]

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsIncidence

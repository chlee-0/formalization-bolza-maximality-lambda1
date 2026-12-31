/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsTail

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsFrontier

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.CompactCollarCore MetricPants.CollarCompressionMap
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffsTail
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

private theorem preimage_tailImage (hz : X.val.projection z ∈ D.side b)
    (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) (q : Adjacent A b) :
    (sideChart e ∘ view (A := A) hz) ⁻¹' tailImage e δ q = cutTail hz δ q := by
  ext p
  constructor
  · rintro ⟨x, hx, hxp⟩
    have h := (sideChart_openEmbedding e).injective hxp
    change view (A := A) hz p ∈ actualTail A b δ q
    exact h ▸ hx
  · intro hp
    exact ⟨view (A := A) hz p, hp, rfl⟩

private theorem mem_frontier_tailImage_iff (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (q : Adjacent A b) (p : CutInterior A b z) :
    sideChart e (view (A := A) hz p) ∈ frontier (tailImage e (halfWidth R) q) ↔
      p ∈ frontier (cutTail hz (halfWidth R) q) := by
  have he := (sideChart_openEmbedding e).comp (view (A := A) hz).isOpenEmbedding
  change p ∈ (sideChart e ∘ view (A := A) hz) ⁻¹' frontier (tailImage e (halfWidth R) q) ↔ _
  rw [he.isOpenMap.preimage_frontier_eq_frontier_preimage he.continuous, preimage_tailImage]

/-- The frontier of the removed radial tail inside the reference open pants
is precisely the compressed circle of its own signed cuff. -/
theorem frontier_tailImage_inter_pants (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) :
    frontier (tailImage e (halfWidth R) q) ∩ (complexCoordinate '' interior pantsRegion) =
      range (cuffParam T R hR e q) := by
  rw [← range_sideChart e]
  ext w
  constructor
  · rintro ⟨hw, ⟨x, rfl⟩⟩
    let p := (view (A := A) hz).symm x
    have hx : view (A := A) hz p = x := (view (A := A) hz).apply_symm_apply x
    have hp := (mem_frontier_tailImage_iff T R hR e q p).mp (hx.symm ▸ hw)
    obtain ⟨θ, hθ⟩ := (mem_frontier_cutTail_iff (T q) hR (halfWidth R) (halfWidth_le R) p).mp hp
    refine ⟨θ, (cuffParam_at_cutoff T R hR e q θ).trans ?_⟩
    exact (congrArg (sideChart e ∘ view (A := A) hz) (Subtype.ext hθ)).trans (congrArg (sideChart e) hx)
  · rintro ⟨θ, rfl⟩
    let u : CollarCoord R := (⟨(halfWidth R).val, (halfWidth R).property.le, halfWidth_le R⟩, θ)
    let p : CutInterior A b z :=
      ⟨closedCollar (T q) hR u, closedCollar_positive (T q) hR u (halfWidth R).property⟩
    have hp := (mem_frontier_cutTail_iff (T q) hR (halfWidth R) (halfWidth_le R) p).mpr ⟨θ, rfl⟩
    rw [cuffParam_at_cutoff T R hR e q θ]
    exact ⟨(mem_frontier_tailImage_iff T R hR e q p).mpr hp,
      mem_range_self (view (A := A) hz p)⟩

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsFrontier

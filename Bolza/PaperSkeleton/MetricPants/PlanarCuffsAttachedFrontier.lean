/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsAttached
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsFrontier

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsAttachedFrontier

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutCollarLift MetricPants.CollarCompressionMap MetricPants.PlanarEnds
open MetricPants.PlanarCuffsChart MetricPants.PlanarCuffsReference MetricPants.PlanarCuffsAttached
open MetricPants.PlanarCuffsFrontier
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

private theorem frontier_attachedTail_subset_referenceInterior (e : D.side b ≃ₜ interior pantsRegion)
    (δ : Width) (f : Adjacent A b ≃ Fin 3)
    (hm : ∀ i, Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i)) (i : Fin 3) :
    frontier (attachedTail e δ f i) ⊆ complexCoordinate '' interior pantsRegion := by
  intro p hp
  apply (mem_referenceInterior_iff p).mpr
  intro j
  apply lt_of_not_ge
  intro hj
  have hV : p ∈ attachedTail e δ f j := Or.inr hj
  by_cases he : i = j
  · subst j
    rw [(isOpen_attachedTail e δ f i (hm i)).frontier_eq] at hp
    exact hp.2 hV
  · exact disjoint_left.mp (Disjoint.frontier_left (isOpen_attachedTail e δ f j (hm j))
      (pairwise_disjoint_attachedTail e δ f he)) hp hV

/-- Attaching the reference end removes its reference circle from the
frontier. The only frontier left is the labelled compressed cuff. -/
theorem frontier_attachedTail (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (f : Adjacent A b ≃ Fin 3)
    (hm : ∀ i, Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i)) (i : Fin 3) :
    frontier (attachedTail e (halfWidth R) f i) = range (cuffParam T R hR e (f.symm i)) := by
  let δ := halfWidth R
  let U := tailImage e δ (f.symm i)
  let V := attachedTail e δ f i
  have hU := isOpen_tailImage e δ (f.symm i)
  have hV := isOpen_attachedTail e δ f i (hm i)
  have hclosed : IsClosed (referenceOutside i) :=
    isClosed_le (continuous_referenceGap i) continuous_const
  change frontier V = _
  rw [← frontier_tailImage_inter_pants T R hR e (f.symm i)]
  change frontier V = frontier U ∩ (complexCoordinate '' interior pantsRegion)
  ext p
  constructor
  · intro hp
    have hP := frontier_attachedTail_subset_referenceInterior e δ f hm i hp
    have hO : p ∉ referenceOutside i := not_le_of_gt ((mem_referenceInterior_iff p).mp hP i)
    rw [hV.frontier_eq] at hp
    have hcl : p ∈ closure (U ∪ referenceOutside i) := hp.1
    rw [closure_union, hclosed.closure_eq] at hcl
    rw [hU.frontier_eq]
    rcases hcl with hcu | hco
    · exact ⟨⟨hcu, fun hu => hp.2 (Or.inl hu)⟩, hP⟩
    · exact (hO hco).elim
  · rintro ⟨hp, hP⟩
    have hO : p ∉ referenceOutside i := not_le_of_gt ((mem_referenceInterior_iff p).mp hP i)
    rw [hU.frontier_eq] at hp
    rw [hV.frontier_eq]
    refine ⟨closure_mono (show U ⊆ V from subset_union_left) hp.1, ?_⟩
    rintro (hu | ho)
    · exact hp.2 hu
    · exact hO ho

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsAttachedFrontier

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsRange
public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsGeometry
public import Bolza.PaperSkeleton.MetricPants.SeamComplementCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsComplement

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.LiftedSides MetricPants.CutArcLift MetricPants.CutCollarLift
open MetricPants.CutClosedCollar MetricPants.CollarCompressionMap MetricPants.SignedCollarBoundary
open MetricPants.SeamLiftData MetricPants.ProjectedSeamDisjoint
open MetricPants.PlanarEnds MetricPants.CompressedJordanWalks
open MetricPants.PlanarCuffs MetricPants.PlanarCuffsChart
open MetricPants.PlanarCuffsAttached MetricPants.PlanarCuffsAttachedFrontier
open MetricPants.ActualPlanarSeamsBase MetricPants.ActualChamberLiftsRange
open MetricPants.SeamComplementCover
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

variable (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width)
variable (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
variable {f : Adjacent A b ≃ Fin 3}

private theorem chart_mem_interior_iff (H : PlanarCuffRegions T R hR e f) (p : Cut A b z) :
    cutToComplex T R hR e p ∈ interior (core A b e (halfWidth R)) ↔
      p ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  let F := cutToComplex T R hR e
  let V := attachedTail e (halfWidth R) f
  have hcore : core A b e (halfWidth R) = (⋃ i, V i)ᶜ :=
    core_eq_compl_iUnion_attachedTail e _ f
  have hm (i : Fin 3) : Matches (pullback planarEnds e) (actualEnds A b) i (f.symm i) := by
    simpa only [f.apply_symm_apply] using (H.ends_match (f.symm i)).2
  have hout (i : Fin 3) : F p ∉ V i := by
    have hp : F p ∈ core A b e (halfWidth R) :=
      range_cutToComplex T R hR e ▸ mem_range_self p
    rw [hcore] at hp
    exact fun h => hp (mem_iUnion.mpr ⟨i, h⟩)
  have hcl (i : Fin 3) : F p ∈ closure (V i) ↔ p ∈ signedBoundary hz (f.symm i) := by
    have hf : F p ∈ frontier (V i) ↔ p ∈ signedBoundary hz (f.symm i) := by
      rw [frontier_attachedTail T R hR e f hm i]
      exact cutChart_mem_range_cuffParam_iff T R hR e (f.symm i) p
    rw [(isOpen_attachedTail e _ f i (hm i)).frontier_eq] at hf
    exact ⟨fun h => hf.mp ⟨h, hout i⟩, fun h => (hf.mpr h).1⟩
  change F p ∈ interior (core A b e (halfWidth R)) ↔ _
  rw [hcore, interior_compl, iUnion_three, closure_union (s := V 0) (t := V 1 ∪ V 2),
    closure_union (s := V 1) (t := V 2), ← iUnion_three (fun i => closure (V i))]
  constructor
  · intro hp
    by_contra hn
    obtain ⟨q, hq⟩ := cut_outside_interior_signed hz p hn
    have hq' : p ∈ signedBoundary hz (f.symm (f q)) := by simpa only [f.symm_apply_apply] using hq
    exact hp (mem_iUnion.mpr ⟨f q, (hcl (f q)).mpr hq'⟩)
  · intro hp h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact signedBoundary_outside hz (f.symm i) ((hcl i).mp hi) hp

/-- The ambient planar interior is the image of the actual cut interior. -/
theorem chart_cutInterior (H : PlanarCuffRegions T R hR e f) :
    cutToComplex T R hR e '' cutInterior X.val (piece X.val (D.side b) z) =
      interior (core A b e (halfWidth R)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (chart_mem_interior_iff T R hR e H p).mpr hp
  · intro w hw
    have hw' : w ∈ range (cutToComplex T R hR e) :=
      (range_cutToComplex T R hR e).symm ▸ interior_subset hw
    obtain ⟨p, rfl⟩ := hw'
    exact ⟨p, (chart_mem_interior_iff T R hR e H p).mp hw, rfl⟩

/-- Removing the actual projected seams commutes with the injective chart. -/
theorem chart_seamComplement (H : PlanarCuffRegions T R hR e f) (S : Fin 3 → SeamLift A b z) :
    let F := cutToComplex T R hR e
    F '' seamComplement S =
      interior (core A b e (halfWidth R)) \ ⋃ i, range (F ∘ projectedSegment (S i)) := by
  let F := cutToComplex T R hR e
  have hF : Function.Injective F := (cutChart_embedding T R hR e).injective
  change F '' (cutInterior X.val (piece X.val (D.side b) z) \
    ⋃ i, range (projectedSegment (S i))) = _
  rw [image_sdiff hF, chart_cutInterior T R hR e H, image_iUnion]
  simp only [range_comp, F]

end Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsComplement

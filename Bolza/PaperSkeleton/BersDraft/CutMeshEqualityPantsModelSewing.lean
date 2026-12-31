/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
import all Bolza.HyperbolicPants.PlanarHalfDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsModelSewing

open Set Topology Function Metric
open PaperSkeleton.Theta (pantsRegion)
open HyperbolicPants.PlanarPants
open CutMeshEqualityPantsArcAttachment

abbrev AxisPoints := {p : upper // p.val.2 = 0}

def axisPoint (p : AxisPoints) : upper := p.val

abbrev PlanarSewing := ArcAttachment axisPoint axisPoint

private theorem upper_lower_respects :
    ∀ x y, attachRelation axisPoint axisPoint x y →
      Sum.elim upperIn lowerIn x = Sum.elim upperIn lowerIn y := by
  rintro x y ⟨p, rfl, rfl⟩
  exact (upper_eq_lower_iff p.val p.val).mpr ⟨rfl, p.property⟩

private theorem upper_lower_cross (p q : upper) (h : upperIn p = lowerIn q) :
    leftPoint axisPoint axisPoint p = rightPoint axisPoint axisPoint q := by
  obtain ⟨rfl, hp⟩ := (upper_eq_lower_iff p q).mp h
  exact Quot.sound (r := attachRelation axisPoint axisPoint) ⟨⟨p, hp⟩, rfl, rfl⟩

private theorem upper_lower_reflects (x y : upper ⊕ upper)
    (h : Sum.elim upperIn lowerIn x = Sum.elim upperIn lowerIn y) :
    Quot.mk (attachRelation axisPoint axisPoint) x = Quot.mk (attachRelation axisPoint axisPoint) y := by
  cases x with
  | inl p =>
    cases y with
    | inl q => exact congrArg (leftPoint axisPoint axisPoint) (upperIn_injective h)
    | inr q => exact upper_lower_cross p q h
  | inr p =>
    cases y with
    | inl q => exact (upper_lower_cross q p h.symm).symm
    | inr q => exact congrArg (rightPoint axisPoint axisPoint) (lowerIn_injective h)

private theorem upper_lower_surjective : Surjective (Sum.elim upperIn lowerIn) := by
  intro y
  have hy : y ∈ range upperIn ∪ range lowerIn := by rw [upper_lower_cover]; exact mem_univ _
  rcases hy with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨Sum.inl p, rfl⟩
  · exact ⟨Sum.inr p, rfl⟩

/-- The canonical sewing by the three real-axis seams is exactly the
compact planar pants. This fixes the model map on both planar halves. -/
theorem exists_model_sewing_homeomorph :
    ∃ E : PlanarSewing ≃ₜ pantsRegion,
      (∀ p, E (leftPoint axisPoint axisPoint p) = upperIn p) ∧
      (∀ p, E (rightPoint axisPoint axisPoint p) = lowerIn p) := by
  letI upperCompact : CompactSpace upper :=
    isCompact_iff_compactSpace.mp HyperbolicPants.PlanarHalfDisk.upper_compact
  let F : PlanarSewing → pantsRegion := Quot.lift (Sum.elim upperIn lowerIn) upper_lower_respects
  have hc : Continuous F := continuous_quot_lift _ (upperIn_continuous.sumElim lowerIn_continuous)
  have hi : Injective F := by
    intro x y h
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    exact upper_lower_reflects p q h
  have hs : Surjective F := by
    intro y
    obtain ⟨p, hp⟩ := upper_lower_surjective y
    exact ⟨Quot.mk _ p, hp⟩
  exact ⟨(Equiv.ofBijective F ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    fun _ => rfl, fun _ => rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsModelSewing

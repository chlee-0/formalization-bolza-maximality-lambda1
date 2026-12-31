/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeLift
public import Mathlib.Data.Set.Card
import Bolza.G4TorusSidesConsecutiveContacts

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCoreReturn

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.SimpleGeodesics (simpleGeodesic_axis_injective)
open G4AmbientBridgeCylinder G4AmbientBridgeLift
open G4TorusSidesConsecutiveContacts (exists_adjacent_distinct_marks)
open scoped UpperHalfPlane

private theorem ordered_core_marks {P : Set Cylinder} {v w : Cylinder}
    (hv : v ∈ P) (hv₀ : v.1 = 0) (hw : w ∈ P) (hw₀ : w.1 = 0)
    (hne : v ≠ w) :
    ∃ s t : ℝ, s ∈ Ico 0 1 ∧ t ∈ Ico 0 1 ∧ s < t ∧
      (0, (s : UnitAddCircle)) ∈ P ∧ (0, (t : UnitAddCircle)) ∈ P := by
  letI circlePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let s := AddCircle.equivIco (1 : ℝ) 0 v.2
  let t := AddCircle.equivIco (1 : ℝ) 0 w.2
  have hs : (s.val : UnitAddCircle) = v.2 := AddCircle.coe_equivIco
  have ht : (t.val : UnitAddCircle) = w.2 := AddCircle.coe_equivIco
  have heₛ : (0, (s.val : UnitAddCircle)) = v := Prod.ext hv₀.symm hs
  have heₜ : (0, (t.val : UnitAddCircle)) = w := Prod.ext hw₀.symm ht
  have hne' : s.val ≠ t.val := fun he =>
    hne (heₛ.symm.trans ((congrArg (fun r : ℝ => ((0 : ℝ), (r : UnitAddCircle))) he).trans heₜ))
  have hs' : s.val ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using s.property
  have ht' : t.val ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using t.property
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨s, t, hs', ht', h, heₛ.symm ▸ hv, heₜ.symm ▸ hw⟩
  · exact ⟨t, s, ht', hs', h, heₜ.symm ▸ hw, heₛ.symm ▸ hv⟩

/-- Two core contacts with a compact lifted trace in finite position
give an adjacent pair with distinct projections and a contact-free
open span within one period. -/
theorem exists_adjacent_core_contacts {X : Surface} {g : X.group}
    (a : AxisData X g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    {P : Set Cylinder} (hfinite : (cylinderProjection a '' P ∩ range ξ.path).Finite)
    {v w : Cylinder} (hv : v ∈ P) (hv₀ : v.1 = 0) (hw : w ∈ P) (hw₀ : w.1 = 0)
    (hne : v ≠ w) :
    ∃ s t : ℝ, s ∈ Ico 0 1 ∧ t ∈ Ico 0 1 ∧ s < t ∧
      (0, (s : UnitAddCircle)) ∈ P ∧ (0, (t : UnitAddCircle)) ∈ P ∧
      cylinderProjection a (0, (s : UnitAddCircle)) ≠
        cylinderProjection a (0, (t : UnitAddCircle)) ∧
      ∀ u ∈ Ioo s t, (0, (u : UnitAddCircle)) ∉ P := by
  let H (t : ℝ) : Cylinder := (0, (t : UnitAddCircle))
  let f := cylinderProjection a ∘ H
  let S := Ico (0 : ℝ) 1 ∩ H ⁻¹' P
  have hf (t : ℝ) : f t = X.projection (axisLift a t) := by
    change cylinderProjection a (0, (t : UnitAddCircle)) = _
    rw [← cylinderPoint_axis a t, cylinderProjection_point]
  have hi : InjOn f (Ico (0 : ℝ) 1) := by
    intro r hr t ht he
    exact simpleGeodesic_axis_injective ξ a hξ hlen hr ht
      ((hf r).symm.trans (he.trans (hf t)))
  have hSi : InjOn f S := hi.mono inter_subset_left
  have hSfin : S.Finite := by
    apply (Set.finite_image_iff hSi).mp
    apply hfinite.subset
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨H u, hu.2, rfl⟩, (projected_core ξ a hξ hlen).subset
      ⟨H u, ⟨rfl, mem_univ _⟩, rfl⟩⟩
  obtain ⟨u, v', hu, hv', huv, hPu, hPv⟩ := ordered_core_marks hv hv₀ hw hw₀ hne
  obtain ⟨s, t, hs, ht, _, hst, _, hmarks, hd⟩ :=
    exists_adjacent_distinct_marks f hSfin (show u ∈ S from ⟨hu, hPu⟩)
      (show v' ∈ S from ⟨hv', hPv⟩) huv (fun he => huv.ne (hi hu hv' he))
  refine ⟨s, t, hs.1, ht.1, hst, hs.2, ht.2, hmarks, ?_⟩
  intro u hu hP
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hs.1.1.trans hu.1.le, hu.2.trans ht.1.2⟩
  exact disjoint_left.mp hd hu ⟨hu', hP⟩

end Bolza.G4TorusSidesCoreReturn

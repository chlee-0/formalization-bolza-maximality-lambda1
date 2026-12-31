/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
import Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleImage

open Set Topology Function
open CutTopologyAngularLift
open scoped unitInterval

private theorem circle_path_surjective (a : C(unitInterval, UnitAddCircle))
    (hclose : a 1 = a 0) (hinj : InjOn a {t | (t : ℝ) < 1}) : Surjective a := by
  obtain ⟨f, n, hf, he, hn⟩ := exists_unit_lift a hclose hinj
  have hend : f 1 = f 0 + 1 ∨ f 0 = f 1 + 1 := by
    rcases hn with rfl | rfl
    · exact Or.inl (by simpa using he)
    · exact Or.inr (by norm_num at he; linarith)
  intro θ
  rcases hend with h | h
  · let r := AddCircle.equivIco (1 : ℝ) (f 0) θ
    have hr : r.val ∈ Icc (f 0) (f 1) := ⟨r.property.1, by rw [h]; exact r.property.2.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 f.continuous hr
    exact ⟨t, (hf t).symm.trans ((congrArg (fun u : ℝ => (u : UnitAddCircle)) ht).trans
      AddCircle.coe_equivIco)⟩
  · let r := AddCircle.equivIco (1 : ℝ) (f 1) θ
    have hr : r.val ∈ Icc (f 1) (f 0) := ⟨r.property.1, by rw [h]; exact r.property.2.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 f.continuous hr
    exact ⟨t, (hf t).symm.trans ((congrArg (fun u : ℝ => (u : UnitAddCircle)) ht).trans
      AddCircle.coe_equivIco)⟩

/-- An injective continuous map of the period-one circle exhausts the
circle. The once-around lift has displacement one in either orientation. -/
theorem unitAddCircle_surjective_of_injective (g : UnitAddCircle → UnitAddCircle)
    (hg : Continuous g) (hi : Injective g) : Surjective g := by
  let a : C(unitInterval, UnitAddCircle) :=
    ⟨fun t => g (t.val : UnitAddCircle),
      hg.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtypeVal)⟩
  have hperiod : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have ha : Surjective a := circle_path_surjective a (congrArg g hperiod) (by
    intro s hs t ht h
    change s.val < 1 at hs
    change t.val < 1 at ht
    change g (s.val : UnitAddCircle) = g (t.val : UnitAddCircle) at h
    have hs' : s.val ∈ Ico (0 : ℝ) (0 + 1) := ⟨s.property.1, by rw [zero_add]; exact hs⟩
    have ht' : t.val ∈ Ico (0 : ℝ) (0 + 1) := ⟨t.property.1, by rw [zero_add]; exact ht⟩
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hs' ht').mp (hi h)))
  intro θ
  obtain ⟨t, ht⟩ := ha θ
  exact ⟨(t.val : UnitAddCircle), ht⟩

/-- A continuous injection of a labelled circle into a second circle
has the entire second circle as its image. -/
theorem image_eq_of_circle_inclusion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (es : UnitAddCircle ≃ₜ s) (et : UnitAddCircle ≃ₜ t)
    (g : X → Y) (hg : Continuous g) (hi : InjOn g s) (hsub : g '' s ⊆ t) : g '' s = t := by
  let f (u : UnitAddCircle) : t := ⟨g (es u).val, hsub ⟨(es u).val, (es u).property, rfl⟩⟩
  have hf : Continuous f := (hg.comp (continuous_subtypeVal.comp es.continuous)).subtype_mk _
  have hfi : Injective f := by
    intro u v h
    have hval : g (es u).val = g (es v).val := congrArg Subtype.val h
    exact es.injective (Subtype.ext (hi (es u).property (es v).property hval))
  have honto := unitAddCircle_surjective_of_injective (et.symm ∘ f)
    (et.symm.continuous.comp hf) (et.symm.injective.comp hfi)
  refine subset_antisymm hsub ?_
  intro y hy
  obtain ⟨u, hu⟩ := honto (et.symm ⟨y, hy⟩)
  exact ⟨(es u).val, (es u).property, congrArg Subtype.val (et.symm.injective hu)⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleImage

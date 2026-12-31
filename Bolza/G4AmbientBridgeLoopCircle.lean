/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Instances.AddCircle.Real
import Bolza.ThinPartFermiQuotient
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Topology.Order.ProjIcc

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeLoopCircle

open Set Topology
open Bolza.PaperSkeleton.Straightening.Simplicity (reduce_period)
open Bolza.ThinPartFermiQuotient (circle_eq_iff)

private theorem represented_angle (v : UnitAddCircle) :
    ∃ t : unitInterval, (t : ℝ) < 1 ∧ ((t : ℝ) : UnitAddCircle) = v := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨t, n, ht, he⟩ := reduce_period 0 s
  rw [zero_add] at ht
  exact ⟨⟨t, ht.1, ht.2.le⟩, ht.2, (circle_eq_iff _ _).mpr ⟨n, he⟩⟩

/-- Parametrize a loop with one identified endpoint pair by its circle. -/
theorem exists_circle_of_loop {Y : Type*} [TopologicalSpace Y] {x : Y}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) :
    ∃ f : C(UnitAddCircle, Y), Function.Injective f ∧ range f = range p := by
  let F : ℝ → Y := p ∘ Set.projIcc 0 1 zero_le_one
  have hF : Continuous F := p.continuous.comp continuous_projIcc
  have he (t : unitInterval) : F (t : ℝ) = p t :=
    congrArg p (Set.projIcc_of_mem zero_le_one t.property)
  have hzero : F 0 = p 0 := by simpa only [Set.Icc.coe_zero] using he 0
  have hone : F 1 = p 1 := by simpa only [Set.Icc.coe_one] using he 1
  have hend : F 0 = F 1 := hzero.trans (p.source.trans (p.target.symm.trans hone.symm))
  let f : C(UnitAddCircle, Y) := ⟨AddCircle.liftIco 1 0 F,
    AddCircle.liftIco_zero_continuous hend hF.continuousOn⟩
  have hval (t : unitInterval) (ht : (t : ℝ) < 1) : f ((t : ℝ) : UnitAddCircle) = p t := by
    change AddCircle.liftIco 1 0 F ((t : ℝ) : UnitAddCircle) = p t
    have hmem : (t : ℝ) ∈ Ico 0 1 := ⟨t.property.1, ht⟩
    rw [AddCircle.liftIco_zero_coe_apply hmem, he t]
  refine ⟨f, ?_, ?_⟩
  · intro s t h
    obtain ⟨u, hu, rfl⟩ := represented_angle s
    obtain ⟨v, hv, rfl⟩ := represented_angle t
    rw [hval u hu, hval v hv] at h
    exact congrArg (fun w : unitInterval => ((w : ℝ) : UnitAddCircle)) (hp hu hv h)
  · apply Subset.antisymm
    · rintro _ ⟨θ, rfl⟩
      obtain ⟨t, ht, rfl⟩ := represented_angle θ
      exact ⟨t, (hval t ht).symm⟩
    · rintro _ ⟨t, rfl⟩
      by_cases h : t = 1
      · subst t
        have hz : ((0 : unitInterval) : ℝ) < 1 := by
          rw [Set.Icc.coe_zero]
          exact zero_lt_one
        exact ⟨((↑(0 : unitInterval) : ℝ) : UnitAddCircle), (hval 0 hz).trans (p.source.trans p.target.symm)⟩
      · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => h (Subtype.ext he))
        exact ⟨((t : ℝ) : UnitAddCircle), hval t ht⟩

end Bolza.G4AmbientBridgeLoopCircle

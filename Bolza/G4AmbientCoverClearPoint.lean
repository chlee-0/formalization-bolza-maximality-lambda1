/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.PeriodCircle
import all Bolza.PeakMarkedChart.G5ExteriorSlit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverClearPoint

open Set Topology
open PeakMarkedChart.PeriodCircle (periodHomeomorph)
open PeakMarkedChart.G5ExteriorSlit (embedded_circle_surjective)

/-- Two embedded circles cannot be properly contained one in the other. -/
theorem exists_moving_point_off_fixed {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {x y : Y} (p : Path x x) (q : Path y y)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1}) (hne : range p ≠ range q) :
    (range p \ range q).Nonempty := by
  by_contra hn
  have hsub : range p ⊆ range q := fun z hz => by
    by_contra hzq
    exact hn ⟨z, hz, hzq⟩
  let E := periodHomeomorph q hq
  let f : C(unitInterval, UnitAddCircle) :=
    ⟨fun t => E.symm ⟨p t, hsub (mem_range_self t)⟩,
      E.symm.continuous.comp (p.continuous.subtype_mk _)⟩
  have hclose : f 1 = f 0 :=
    congrArg E.symm (Subtype.ext (p.target.trans p.source.symm))
  have hfi : InjOn f {t : unitInterval | (t : ℝ) < 1} := by
    intro s hs t ht h
    exact hp hs ht (congrArg Subtype.val (E.symm.injective h))
  apply hne (hsub.antisymm ?_)
  intro z hz
  obtain ⟨j, hj⟩ := embedded_circle_surjective f hclose hfi (E.symm ⟨z, hz⟩)
  exact ⟨j, congrArg Subtype.val (E.symm.injective hj)⟩

end Bolza.G4AmbientCoverClearPoint

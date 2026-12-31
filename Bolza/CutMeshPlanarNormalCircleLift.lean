/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCircleLift

open Set
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval

/-- The angular representative in the turn starting at the first endpoint. -/
def circleLift (a : ℝ) (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) a x).val

theorem circleLift_mem (a : ℝ) (x : UnitAddCircle) :
    circleLift a x ∈ Ico a (a + 1) :=
  (AddCircle.equivIco (1 : ℝ) a x).property

theorem circlePoint_lift (a : ℝ) (x : UnitAddCircle) :
    circlePoint (circleLift a x) = x :=
  AddCircle.coe_equivIco

theorem circleLift_point {a t : ℝ} (ht : t ∈ Ico a (a + 1)) :
    circleLift a (circlePoint t) = t := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
    (circleLift_mem a (circlePoint t)) ht).mp
  exact circlePoint_lift a (circlePoint t)

theorem circleLift_gt {a : ℝ} {x : UnitAddCircle} (hx : x ≠ circlePoint a) :
    a < circleLift a x := by
  refine lt_of_le_of_ne (circleLift_mem a x).1 ?_
  intro h
  exact hx ((circlePoint_lift a x).symm.trans (congrArg circlePoint h.symm))

/-- The two open angular arcs avoid the two marked endpoints. -/
theorem circle_arc_subset_punctured {a t : ℝ} (hat : a < t) (hta : t < a + 1)
    {s : Set ℝ} (hs : s ⊆ Ioo a t ∪ Ioo t (a + 1)) :
    circlePoint '' s ⊆ ({circlePoint a, circlePoint t} : Set UnitAddCircle)ᶜ := by
  rintro _ ⟨w, hw, rfl⟩ hm
  have ha : a < w := (hs hw).elim (fun h => h.1) (fun h => hat.trans h.1)
  have hb : w < a + 1 := (hs hw).elim (fun h => h.2.trans hta) (fun h => h.2)
  have hne : w ≠ t := (hs hw).elim (fun h => h.2.ne) (fun h => h.1.ne.symm)
  rcases mem_insert_iff.mp hm with he | he
  · exact ha.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
      ⟨ha.le, hb⟩ ⟨le_rfl, hat.trans hta⟩).mp he).symm
  · exact hne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
      ⟨ha.le, hb⟩ ⟨hat.le, hta⟩).mp (mem_singleton_iff.mp he))

end Bolza.CutMeshPlanarNormalCircleLift

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.AnnularSlit

open Set Topology Function
open scoped unitInterval

def angle (t : unitInterval) : UnitAddCircle := (t : ℝ)

theorem angle_surjective : Surjective angle := by
  intro u
  let s := AddCircle.equivIco (1 : ℝ) 0 u
  have hs : s.val ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using s.property
  exact ⟨⟨s.val, hs.1, hs.2.le⟩, AddCircle.coe_equivIco⟩

private theorem angle_ends : angle 1 = angle 0 := by
  change ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_period, AddCircle.coe_zero]

private theorem angle_inj_of_lt {s t : unitInterval} (hs : s.val < 1) (ht : t.val < 1)
    (he : angle s = angle t) : s = t := by
  have sm : s.val ∈ Ico (0 : ℝ) (0 + 1) := ⟨s.property.1, by simpa only [zero_add] using hs⟩
  have tm : t.val ∈ Ico (0 : ℝ) (0 + 1) := ⟨t.property.1, by simpa only [zero_add] using ht⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico sm tm).mp he)

theorem angle_eq_iff (s t : unitInterval) :
    angle s = angle t ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro he
    by_cases hs : s = 1
    · by_cases ht : t = 1
      · exact Or.inl (hs.trans ht.symm)
      · have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
        have hz : angle 0 = angle t :=
          angle_ends.symm.trans ((congrArg angle hs).symm.trans he)
        exact Or.inr (Or.inr ⟨hs, (angle_inj_of_lt zero_lt_one ht' hz).symm⟩)
    · have hs' : s.val < 1 := lt_of_le_of_ne s.property.2 (fun h => hs (Subtype.ext h))
      by_cases ht : t = 1
      · have hz : angle s = angle 0 := he.trans ((congrArg angle ht).trans angle_ends)
        exact Or.inr (Or.inl ⟨angle_inj_of_lt hs' zero_lt_one hz, ht⟩)
      · have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
        exact Or.inl (angle_inj_of_lt hs' ht' he)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact angle_ends.symm
    · exact angle_ends

/-- The rectangle cut along the interval over angular coordinate zero. -/
def projection : C(unitInterval × unitInterval, unitInterval × UnitAddCircle) :=
  ⟨fun w => (w.1, angle w.2), continuous_fst.prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtypeVal.comp continuous_snd))⟩

theorem projection_surjective : Surjective projection := by
  intro w
  obtain ⟨t, ht⟩ := angle_surjective w.2
  exact ⟨(w.1, t), Prod.ext rfl ht⟩

theorem projection_eq_iff (p q : unitInterval × unitInterval) :
    projection p = projection q ↔ p.1 = q.1 ∧
      (p.2 = q.2 ∨ (p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0)) := by
  rw [Prod.ext_iff]
  exact and_congr_right fun _ => angle_eq_iff p.2 q.2

/-- Traverse the four sides in boundary order, starting on the lower torus bank. -/
def side : Fin 4 → unitInterval → unitInterval × unitInterval :=
  ![fun t => (0, t), fun t => (t, 1), fun t => (1, unitInterval.symm t),
    fun t => (unitInterval.symm t, 0)]

theorem side_continuous (i : Fin 4) : Continuous (side i) := by
  fin_cases i
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk unitInterval.continuous_symm
  · exact unitInterval.continuous_symm.prodMk continuous_const

theorem side_injective (i : Fin 4) : Injective (side i) := by
  intro t u h
  fin_cases i
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h
  · exact unitInterval.symm_bijective.injective (congrArg Prod.snd h)
  · exact unitInterval.symm_bijective.injective (congrArg Prod.fst h)

theorem seam_pair (t : unitInterval) : projection (side 1 t) =
    projection (side 3 (unitInterval.symm t)) := by
  apply (projection_eq_iff _ _).mpr
  exact ⟨(unitInterval.symm_symm t).symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

end Bolza.PeakMarkedChart.AnnularSlit

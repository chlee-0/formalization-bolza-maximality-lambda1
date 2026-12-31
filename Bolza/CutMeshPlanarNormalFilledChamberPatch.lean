/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberAngle
public import Bolza.CutMeshPlanarNormalChamberRadial
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFilledChamberPatch

open Set
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff angle_surjective)
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalChamberRadial CutMeshPlanarNormalChamberAngle

/-- The filled chamber carries every original outer angle at radius
one. Away from its central vertex it has exactly the angular circle
fibres, and at its central vertex all angles are identified. -/
theorem exists_filled_chamber_patch (U : CenteredBody ℂ)
    (A : UnitAddCircle ≃ₜ ↥(frontier U.carrier)) :
    ∃ F : unitInterval × unitInterval → ℂ, Continuous F ∧ range F = U.carrier ∧
      (∀ x, F (1, x) = (A (angle x)).val) ∧
      (∀ t x, F (t, x) ∈ frontier U.carrier ↔ t = 1) ∧
      ∀ t s x y, F (t, x) = F (s, y) ↔ t = s ∧ (t = 0 ∨ angle x = angle y) := by
  let F (z : unitInterval × unitInterval) := z.1.val • (A (angle z.2)).val
  have hF : Continuous F := (continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp (A.continuous.comp (chamber_angle_projection_continuous.comp continuous_snd)))
  have hg (t x : unitInterval) : gauge U.carrier (F (t, x)) = t.val := by
    change gauge U.carrier (t.val • (A (angle x)).val) = t.val
    rw [gauge_smul_of_nonneg t.property.1, smul_eq_mul,
      (gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds).mpr (A (angle x)).property, mul_one]
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨t, x⟩, rfl⟩
      exact (mem_body_iff_gauge U _).mpr ((hg t x).trans_le t.property.2)
    · intro hz
      by_cases h : z = 0
      · subst z
        exact ⟨(0, 0), zero_smul ℝ _⟩
      · obtain ⟨⟨t, v⟩, he, _⟩ := radial_chamber_point U hz h
        obtain ⟨a, ha⟩ := A.surjective v
        obtain ⟨x, hx⟩ := angle_surjective a
        refine ⟨(⟨t.val, t.property.1.le, t.property.2⟩, x), ?_⟩
        change t.val • (A (angle x)).val = z
        rw [hx, ha]
        exact he
  · intro x
    exact one_smul ℝ _
  · intro t x
    rw [← gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds, hg]
    exact ⟨fun h => Subtype.ext (show t.val = (1 : unitInterval).val from h),
      fun h => congrArg Subtype.val h⟩
  · intro t s x y
    constructor
    · intro h
      have hts : t = s := Subtype.ext ((hg t x).symm.trans
        ((congrArg (gauge U.carrier) h).trans (hg s y)))
      subst s
      refine ⟨rfl, or_iff_not_imp_left.mpr fun ht => ?_⟩
      have hne : t.val ≠ 0 := fun hv => ht (Subtype.ext hv)
      have he := congrArg (fun v : ℂ => t.val⁻¹ • v) h
      change t.val⁻¹ • (t.val • (A (angle x)).val) =
        t.val⁻¹ • (t.val • (A (angle y)).val) at he
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at he
      exact A.injective (Subtype.ext he)
    · rintro ⟨rfl, rfl | he⟩
      · change (0 : ℝ) • _ = (0 : ℝ) • _
        rw [zero_smul, zero_smul]
      · change t.val • (A (angle x)).val = t.val • (A (angle y)).val
        rw [he]

end Bolza.CutMeshPlanarNormalFilledChamberPatch

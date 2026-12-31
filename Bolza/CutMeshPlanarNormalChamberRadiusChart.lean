/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberShell
public import Bolza.CutMeshPlanarNormalChamberFrontierCircle
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberRadiusChart

open Set
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalChamberFrontierCircle

/-- The original outer frontier serves as the angular parameter at
all heights of a chamber piece. -/
theorem exists_chamber_frontier_homeomorph {S : Set ℂ} (hc : IsCompact S)
    (hv : Convex ℝ S) (hn : (interior S).Nonempty) :
    Nonempty (UnitAddCircle ≃ₜ ↥(frontier S)) := by
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨a, ha, hi, hr⟩ := exists_frontier_circle hc hv hn
  let f (x : UnitAddCircle) : ↥(frontier S) := ⟨a x, by rw [← hr]; exact mem_range_self x⟩
  have hfi : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨t, ht⟩ := (show x.val ∈ range a by rw [hr]; exact x.property)
    exact ⟨t, Subtype.ext ht⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hfi, hfs⟩) (ha.subtype_mk _)⟩

/-- Height zero is the inner radius and height one is the outer radius. -/
def chamberRadius {ρ : ℝ} (hρ : ρ ≤ 1) (t : unitInterval) : ↥(Icc ρ 1) :=
  ⟨ρ + (1 - ρ) * t.val,
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hρ) t.property.1),
    calc
      _ ≤ ρ + (1 - ρ) * 1 := by
        have h := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hρ)
        linarith only [h]
      _ = 1 := by linarith⟩

theorem chamberRadius_continuous {ρ : ℝ} (hρ : ρ ≤ 1) : Continuous (chamberRadius hρ) :=
  (continuous_const.add (continuous_const.mul continuous_subtypeVal)).subtype_mk _

theorem chamberRadius_injective {ρ : ℝ} (hρ : ρ < 1) :
    Function.Injective (chamberRadius hρ.le) := by
  intro x y h
  have he := congrArg Subtype.val h
  change ρ + (1 - ρ) * x.val = ρ + (1 - ρ) * y.val at he
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr hρ).ne' (add_left_cancel he))

theorem chamberRadius_surjective {ρ : ℝ} (hρ : ρ < 1) :
    Function.Surjective (chamberRadius hρ.le) := by
  intro r
  let x : unitInterval := ⟨(r.val - ρ) / (1 - ρ),
    div_nonneg (sub_nonneg.mpr r.property.1) (sub_nonneg.mpr hρ.le),
    (div_le_one (sub_pos.mpr hρ)).mpr (sub_le_sub_right r.property.2 ρ)⟩
  refine ⟨x, Subtype.ext ?_⟩
  change ρ + (1 - ρ) * ((r.val - ρ) / (1 - ρ)) = r.val
  rw [mul_comm (1 - ρ), div_mul_cancel₀ _ (sub_pos.mpr hρ).ne']
  linarith

theorem chamberRadius_inner_iff {ρ : ℝ} (hρ : ρ < 1) (t : unitInterval) :
    (chamberRadius hρ.le t).val = ρ ↔ t = 0 := by
  have h₀ : (chamberRadius hρ.le 0).val = ρ := by
    change ρ + (1 - ρ) * 0 = ρ
    rw [mul_zero, add_zero]
  exact ⟨fun h => chamberRadius_injective hρ (Subtype.ext (h.trans h₀.symm)),
    fun h => (congrArg (fun u => (chamberRadius hρ.le u).val) h).trans h₀⟩

theorem chamberRadius_outer_iff {ρ : ℝ} (hρ : ρ < 1) (t : unitInterval) :
    (chamberRadius hρ.le t).val = 1 ↔ t = 1 := by
  have h₁ : (chamberRadius hρ.le 1).val = 1 := by
    change ρ + (1 - ρ) * 1 = 1
    linarith
  exact ⟨fun h => chamberRadius_injective hρ (Subtype.ext (h.trans h₁.symm)),
    fun h => (congrArg (fun u => (chamberRadius hρ.le u).val) h).trans h₁⟩

end Bolza.CutMeshPlanarNormalChamberRadiusChart

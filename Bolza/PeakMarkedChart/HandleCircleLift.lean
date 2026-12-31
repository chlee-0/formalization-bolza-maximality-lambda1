/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusOneHoledCircleDegree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.HandleCircleLift

open Set Topology Function
open ThinPartFermiQuotient (circle_eq_iff)
open scoped unitInterval

local instance positiveUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Lift the circle coordinate on an entire overlap rectangle. -/
theorem exists_lift (f : C(unitInterval × unitInterval, UnitAddCircle)) :
    ∃ F : C(unitInterval × unitInterval, ℝ), ∀ w, (F w : UnitAddCircle) = f w := by
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  let E : C(ℝ × ℝ, UnitAddCircle) :=
    ⟨fun w => f (clamp w.1, clamp w.2), f.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))⟩
  let π : ℝ → UnitAddCircle := fun t => t
  have hπ : IsCoveringMap π := AddCircle.isCoveringMap_coe (1 : ℝ)
  let d := AddCircle.equivIco (1 : ℝ) 0 (E (0, 0))
  have hd : π d.val = E (0, 0) := AddCircle.coe_equivIco
  obtain ⟨L, ⟨_, hL⟩, _⟩ := hπ.existsUnique_continuousMap_lifts E (0, 0) d.val hd
  refine ⟨⟨fun w => L (w.1.val, w.2.val), L.continuous.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩, ?_⟩
  rintro ⟨s, t⟩
  refine (congrFun hL (s.val, t.val)).trans ?_
  have hcl (u : unitInterval) : clamp u.val = u :=
    Set.projIcc_of_mem zero_le_one u.property
  exact congrArg (fun w : unitInterval × unitInterval => f w) (Prod.ext (hcl s) (hcl t))

/-- An embedded interval in the circle occupies strictly less than a
full period in the lift. Its image is the interval with the two lifted endpoints. -/
theorem fibre_image (g : C(unitInterval, ℝ))
    (hg : Injective fun t => (g t : UnitAddCircle)) :
    range g = Icc (min (g 0) (g 1)) (max (g 0) (g 1)) ∧
      min (g 0) (g 1) < max (g 0) (g 1) ∧
      max (g 0) (g 1) < min (g 0) (g 1) + 1 := by
  have hinj : Injective g := fun s t h => hg (congrArg (fun x : ℝ => (x : UnitAddCircle)) h)
  have hne : g 0 ≠ g 1 := fun h => zero_ne_one (hinj h)
  have hm : min (g 0) (g 1) ∈ range g := by
    rcases le_total (g 0) (g 1) with h | h
    · rw [min_eq_left h]
      exact mem_range_self 0
    · rw [min_eq_right h]
      exact mem_range_self 1
  have hM : max (g 0) (g 1) ∈ range g := by
    rcases le_total (g 0) (g 1) with h | h
    · rw [max_eq_right h]
      exact mem_range_self 1
    · rw [max_eq_left h]
      exact mem_range_self 0
  have hsub : Icc (min (g 0) (g 1)) (max (g 0) (g 1)) ⊆ range g :=
    (isPreconnected_range g.continuous).ordConnected.out hm hM
  have hle : min (g 0) (g 1) < max (g 0) (g 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  refine ⟨Subset.antisymm ?_ hsub, hle, ?_⟩
  · rcases g.continuous.strictMono_of_inj_boundedOrder' hinj with h | h
    · rintro _ ⟨s, rfl⟩
      exact ⟨(min_le_left _ _).trans (h.monotone (show (0 : unitInterval) ≤ s from s.property.1)),
        (h.monotone (show s ≤ (1 : unitInterval) from s.property.2)).trans (le_max_right _ _)⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨(min_le_right _ _).trans (h.antitone (show s ≤ (1 : unitInterval) from s.property.2)),
        (h.antitone (show (0 : unitInterval) ≤ s from s.property.1)).trans (le_max_left _ _)⟩
  · by_contra! h
    obtain ⟨s, hs⟩ := hm
    obtain ⟨t, ht⟩ := hsub ⟨le_add_of_nonneg_right zero_le_one, h⟩
    have hmod : (g s : UnitAddCircle) = (g t : UnitAddCircle) :=
      (circle_eq_iff _ _).mpr ⟨1, by rw [hs, ht, Int.cast_one]⟩
    have he := congrArg g (hg hmod)
    rw [hs, ht] at he
    linarith

end Bolza.PeakMarkedChart.HandleCircleLift

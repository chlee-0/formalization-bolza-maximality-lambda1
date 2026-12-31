/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundaryArcs
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleArcLift

open Set Function
open CutMeshEqualityPantsCircleInterval CutMeshEqualityPantsBoundaryArcs

private theorem exists_real_lift {x y : UnitAddCircle} (a : Path x y) :
    ∃ f : C(unitInterval, ℝ), ∀ t, circlePoint (f t) = a t := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (a 0)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f := cov.liftPath a.toContinuousMap s hs.symm
  exact ⟨f, fun t => congrFun (cov.liftPath_lifts a.toContinuousMap s hs.symm) t⟩

private theorem real_lift_range_rising {x y : UnitAddCircle} {a : Path x y}
    (ha : Injective a) {f : C(unitInterval, ℝ)}
    (hf : ∀ t, circlePoint (f t) = a t) (hrise : f 0 < f 1) :
    range f = Icc (f 0) (f 1) := by
  have hi : Injective f := fun s t h =>
    ha ((hf s).symm.trans ((congrArg circlePoint h).trans (hf t)))
  have hm : StrictMono f := f.continuous.strictMono_of_inj_boundedOrder hrise.le hi
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨hm.monotone (show (0 : unitInterval) ≤ u from u.property.1),
      hm.monotone (show u ≤ (1 : unitInterval) from u.property.2)⟩
  · intro s hs
    exact intermediate_value_univ (0 : unitInterval) 1 f.continuous hs

private theorem rising_lift_short {x y : UnitAddCircle} {a : Path x y} (hi : Injective a)
    {f : C(unitInterval, ℝ)} (hf : ∀ t, circlePoint (f t) = a t)
    (hR : range f = Icc (f 0) (f 1)) : f 1 < f 0 + 1 := by
  by_contra hn
  have ht : f 0 + 1 ∈ range f := by rw [hR]; exact ⟨by linarith, le_of_not_gt hn⟩
  obtain ⟨w, hw⟩ := ht
  have hh : a w = a 0 :=
    (hf w).symm.trans ((congrArg circlePoint hw).trans ((circlePoint_period (f 0)).trans (hf 0)))
  have hz := hi hh
  rw [hz] at hw
  linarith

private def restReal (s t : ℝ) (u : unitInterval) : ℝ := (s + 1) - ((s + 1) - t) * u.val

private theorem restReal_mem {s t : ℝ} (ht : t < s + 1) (u : unitInterval) :
    restReal s t u ∈ Icc t (s + 1) := by
  have hcoef : 0 ≤ (s + 1) - t := by linarith only [ht]
  have hu := mul_le_mul_of_nonneg_left u.property.2 hcoef
  have hv := mul_nonneg hcoef u.property.1
  change t ≤ (s + 1) - ((s + 1) - t) * u.val ∧
    (s + 1) - ((s + 1) - t) * u.val ≤ s + 1
  constructor <;> linarith only [hu, hv]

private theorem restReal_range {s t : ℝ} (ht : t < s + 1) :
    range (restReal s t) = Icc t (s + 1) := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact restReal_mem ht u
  · intro z hz
    have hcoef : 0 < (s + 1) - t := sub_pos.mpr ht
    refine ⟨⟨((s + 1) - z) / ((s + 1) - t), div_nonneg (sub_nonneg.mpr hz.2) hcoef.le,
      (div_le_iff₀ hcoef).mpr (by linarith only [hz.1])⟩, ?_⟩
    change (s + 1) - ((s + 1) - t) * (((s + 1) - z) / ((s + 1) - t)) = z
    rw [mul_comm ((s + 1) - t), div_mul_cancel₀ _ hcoef.ne']
    ring

private theorem exists_other_arc_rising {x y : UnitAddCircle} (a : Path x y)
    (ha : Injective a) (f : C(unitInterval, ℝ)) (hf : ∀ t, circlePoint (f t) = a t)
    (hf01 : f 0 < f 1) :
    ∃ r : Path x y, Injective r ∧ range a ∪ range r = univ ∧ range a ∩ range r = {x, y} := by
  have hR := real_lift_range_rising ha hf hf01
  have hshort := rising_lift_short ha hf hR
  have hstart : circlePoint (f 0) = x := (hf 0).trans a.source
  have hend : circlePoint (f 1) = y := (hf 1).trans a.target
  let r : Path x y := {
    toFun := fun u => circlePoint (restReal (f 0) (f 1) u)
    continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp (by
      unfold restReal
      fun_prop)
    source' := by
      change circlePoint (restReal (f 0) (f 1) 0) = x
      simpa [restReal] using (circlePoint_period (f 0)).trans hstart
    target' := by
      change circlePoint (restReal (f 0) (f 1) 1) = y
      have h1 : restReal (f 0) (f 1) 1 = f 1 := by simp [restReal] <;> ring
      rw [h1]
      exact hend }
  have hri : Injective r := by
    intro u v h
    have he := circle_interval_inj_right hf01 (restReal_mem hshort u) (restReal_mem hshort v) h
    apply Subtype.ext
    change (f 0 + 1) - ((f 0 + 1) - f 1) * u.val =
      (f 0 + 1) - ((f 0 + 1) - f 1) * v.val at he
    apply mul_left_cancel₀ (sub_ne_zero.mpr hshort.ne')
    linarith only [he]
  have hra : range a = circlePoint '' Icc (f 0) (f 1) := by
    rw [← hR, ← range_comp]
    exact congrArg range (funext (fun u => (hf u).symm))
  have hrr : range r = circlePoint '' Icc (f 1) (f 0 + 1) := by
    rw [← restReal_range hshort, ← range_comp]
    rfl
  refine ⟨r, hri, ?_, ?_⟩
  · rw [hra, hrr, circle_interval_cover]
  · rw [hra, hrr, circle_intervals_meet hf01 hshort, hstart, hend]

/-- An embedded marked arc in a circle determines a parametrized
complementary arc with the same endpoints. -/
theorem exists_other_arc {x y : UnitAddCircle} (a : Path x y) (ha : Injective a) :
    ∃ r : Path x y, Injective r ∧ range a ∪ range r = univ ∧ range a ∩ range r = {x, y} := by
  obtain ⟨f, hf⟩ := exists_real_lift a
  have h01 : f 0 ≠ f 1 := by
    intro he
    have hh := ha ((hf 0).symm.trans ((congrArg circlePoint he).trans (hf 1)))
    exact (by norm_num : (0 : unitInterval) ≠ 1) hh
  rcases lt_or_gt_of_ne h01 with h | h
  · exact exists_other_arc_rising a ha f hf h
  · let g : C(unitInterval, ℝ) := ⟨fun t => f (unitInterval.symm t),
      f.continuous.comp unitInterval.continuous_symm⟩
    have hg (t : unitInterval) : circlePoint (g t) = a.symm t := hf (unitInterval.symm t)
    have hai : Injective a.symm := ha.comp unitInterval.symm_involutive.injective
    have hgr : g 0 < g 1 := by
      change f (unitInterval.symm 0) < f (unitInterval.symm 1)
      simpa using h
    obtain ⟨r, hr, hu, hi⟩ := exists_other_arc_rising a.symm hai g hg hgr
    refine ⟨r.symm, hr.comp unitInterval.symm_involutive.injective, ?_, ?_⟩
    · simpa only [Path.symm_range] using hu
    · simpa only [Path.symm_range, pair_comm] using hi

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleArcLift

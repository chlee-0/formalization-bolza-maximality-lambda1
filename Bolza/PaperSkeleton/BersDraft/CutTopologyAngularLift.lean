/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiQuotient
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift

open Set
open scoped Topology Interval

private theorem strict_intermediate (f : C(unitInterval, ℝ)) {s t : unitInterval}
    (hst : s ≤ t) {y : ℝ} (hlo : min (f s) (f t) < y) (hhi : y < max (f s) (f t)) :
    ∃ w : unitInterval, s < w ∧ w < t ∧ f w = y := by
  have hi : y ∈ [[f s, f t]] := ⟨hlo.le, hhi.le⟩
  obtain ⟨w, hw, he⟩ := intermediate_value_uIcc f.continuous.continuousOn hi
  rw [uIcc_of_le hst] at hw
  have hs : w ≠ s := by
    intro hws
    have hys : y = f s := he.symm.trans (congrArg f hws)
    rcases le_total (f s) (f t) with h | h
    · exact lt_irrefl (f s) (by simpa only [min_eq_left h, hys] using hlo)
    · exact lt_irrefl (f s) (by simpa only [max_eq_left h, hys] using hhi)
  have ht : w ≠ t := by
    intro hwt
    have hyt : y = f t := he.symm.trans (congrArg f hwt)
    rcases le_total (f s) (f t) with h | h
    · exact lt_irrefl (f t) (by simpa only [max_eq_right h, hyt] using hhi)
    · exact lt_irrefl (f t) (by simpa only [min_eq_right h, hyt] using hlo)
  exact ⟨w, lt_of_le_of_ne hw.1 hs.symm, lt_of_le_of_ne hw.2 ht, he⟩

private theorem unequal_endpoints (f : C(unitInterval, ℝ))
    (hf : InjOn f {t | (t : ℝ) < 1}) : f 1 ≠ f 0 := by
  intro he
  let m : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm₀ : (0 : unitInterval) < m := by change (0 : ℝ) < 1 / 2; norm_num
  have hm₁ : m < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hfm : f m ≠ f 0 := fun h =>
    (ne_of_gt hm₀) (hf (show m.val < 1 from hm₁) (by norm_num) h)
  have hdiff : min (f 0) (f m) < max (f 0) (f m) := by
    rcases lt_or_gt_of_ne hfm with h | h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
  let y := (min (f 0) (f m) + max (f 0) (f m)) / 2
  have hlow : min (f 0) (f m) < y := by dsimp [y]; linarith
  have hhigh : y < max (f 0) (f m) := by dsimp [y]; linarith
  obtain ⟨s, _, hs, hfs⟩ := strict_intermediate f hm₀.le hlow hhigh
  obtain ⟨t, ht, ht₁, hft⟩ := strict_intermediate f hm₁.le
    (by simpa only [he, min_comm (f m) (f 0)] using hlow)
    (by simpa only [he, max_comm (f m) (f 0)] using hhigh)
  exact (ne_of_lt (hs.trans ht)) (hf (show s.val < 1 from hs.trans hm₁)
    (show t.val < 1 from ht₁) (hfs.trans hft.symm))

private theorem unit_displacement (a : C(unitInterval, UnitAddCircle))
    (hinj : InjOn a {t | (t : ℝ) < 1}) (f : C(unitInterval, ℝ))
    (hf : ∀ t, (f t : UnitAddCircle) = a t) (n : ℤ) (hn : f 1 = f 0 + (n : ℝ)) :
    n = 1 ∨ n = -1 := by
  have hinjf : InjOn f {t | (t : ℝ) < 1} := by
    intro s hs t ht h
    exact hinj hs ht ((hf s).symm.trans ((congrArg (fun x : ℝ => (x : UnitAddCircle)) h).trans (hf t)))
  have hnonzero : n ≠ 0 := by
    rintro rfl
    exact unequal_endpoints f hinjf (by simpa using hn)
  have hno (j : ℤ) (hlo : min (f 0) (f 1) < f 0 + (j : ℝ))
      (hhi : f 0 + (j : ℝ) < max (f 0) (f 1)) : False := by
    have h01 : (0 : unitInterval) ≤ 1 := by
      change (0 : ℝ) ≤ 1
      norm_num
    obtain ⟨w, hw0, hw1, hw⟩ := strict_intermediate f h01 hlo hhi
    have he := (ThinPartFermiQuotient.circle_eq_iff (f 0) (f w)).mpr ⟨j, hw⟩
    exact (ne_of_gt hw0) (hinj (show w.val < 1 from hw1) (by norm_num)
      ((hf w).symm.trans (he.symm.trans (hf 0))))
  have hu : n ≤ 1 := by
    by_contra h
    have h₂ : (2 : ℤ) ≤ n := by omega
    have h₂R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h₂
    exact hno 1 (by norm_num <;> linarith [min_le_left (f 0) (f 1)])
      (by norm_num <;> linarith [le_max_right (f 0) (f 1)])
  have hl : -1 ≤ n := by
    by_contra h
    have h₂ : n ≤ (-2 : ℤ) := by omega
    have h₂R : (n : ℝ) ≤ -2 := by exact_mod_cast h₂
    exact hno (-1) (by norm_num <;> linarith [min_le_right (f 0) (f 1)])
      (by norm_num <;> linarith [le_max_left (f 0) (f 1)])
  omega

/-- An embedded circle parametrization has a real lift of displacement ±1. -/
theorem exists_unit_lift (a : C(unitInterval, UnitAddCircle))
    (hclose : a 1 = a 0) (hinj : InjOn a {t | (t : ℝ) < 1}) :
    ∃ (f : C(unitInterval, ℝ)) (n : ℤ), (∀ t, (f t : UnitAddCircle) = a t) ∧
      f 1 = f 0 + (n : ℝ) ∧ (n = 1 ∨ n = -1) := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (a 0)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f := cov.liftPath a x hx.symm
  have hf (t : unitInterval) : (f t : UnitAddCircle) = a t :=
    congrFun (cov.liftPath_lifts a x hx.symm) t
  obtain ⟨n, hn⟩ := (ThinPartFermiQuotient.circle_eq_iff (f 0) (f 1)).mp
    ((hf 0).trans (hclose.symm.trans (hf 1).symm))
  exact ⟨f, n, hf, hn, unit_displacement a hinj f hf n hn⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift

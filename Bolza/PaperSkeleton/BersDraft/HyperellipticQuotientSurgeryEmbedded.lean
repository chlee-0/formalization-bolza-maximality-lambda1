/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryArcChoice
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryArcChoice
import Bolza.HyperbolicPants.CuffPath
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryEmbedded

open Set Model Geodesics Hyperelliptic HyperellipticQuotientCuffCircle
open HyperellipticQuotientSurgeryArcChoice
open HyperbolicPants.CuffPath (leftParameter rightParameter)

private theorem join_apply_left {Y : Type*} [TopologicalSpace Y] {x y : Y}
    (P : Path x y) (Q : Path y x) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    (P.trans Q) t = P (leftParameter t ht) := by
  rw [← Path.extend_apply (P.trans Q) t.property, Path.extend_trans_of_le_half _ _ ht]
  exact Path.extend_apply P (leftParameter t ht).property

private theorem join_apply_right {Y : Type*} [TopologicalSpace Y] {x y : Y}
    (P : Path x y) (Q : Path y x) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    (P.trans Q) t = Q (rightParameter t ht) := by
  rw [← Path.extend_apply (P.trans Q) t.property, Path.extend_trans_of_half_le _ _ ht]
  exact Path.extend_apply Q (rightParameter t ht).property

/-- Two injective arcs with reversed endpoints and no other intersections
give a loop injective on its half-open period. -/
theorem trans_injOn_of_opposite_ends {Y : Type*} [TopologicalSpace Y] {x y : Y}
    (P : Path x y) (Q : Path y x) (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hcross : ∀ s t : unitInterval, P s = Q t → (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    InjOn (P.trans Q) {t : unitInterval | (t : ℝ) < 1} := by
  have hleft (s t : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (ht : (t : ℝ) ≤ 1 / 2)
      (he : (P.trans Q) s = (P.trans Q) t) : s = t := by
    rw [join_apply_left P Q s hs, join_apply_left P Q t ht] at he
    have hr := congrArg Subtype.val (hP he)
    change 2 * (s : ℝ) = 2 * (t : ℝ) at hr
    exact Subtype.ext (by linarith)
  have hright (s t : unitInterval) (hs : 1 / 2 ≤ (s : ℝ)) (ht : 1 / 2 ≤ (t : ℝ))
      (he : (P.trans Q) s = (P.trans Q) t) : s = t := by
    rw [join_apply_right P Q s hs, join_apply_right P Q t ht] at he
    have hr := congrArg Subtype.val (hQ he)
    change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hr
    exact Subtype.ext (by linarith)
  have hmix (s t : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (ht : 1 / 2 ≤ (t : ℝ))
      (ht' : (t : ℝ) < 1) (he : (P.trans Q) s = (P.trans Q) t) : s = t := by
    rw [join_apply_left P Q s hs, join_apply_right P Q t ht] at he
    rcases hcross (leftParameter s hs) (rightParameter t ht) he with ⟨_, ht₁⟩ | ⟨hs₁, ht₀⟩
    · have hr := congrArg Subtype.val ht₁
      change 2 * (t : ℝ) - 1 = 1 at hr
      exact False.elim (by linarith)
    · have hra := congrArg Subtype.val hs₁
      have hrb := congrArg Subtype.val ht₀
      change 2 * (s : ℝ) = 1 at hra
      change 2 * (t : ℝ) - 1 = 0 at hrb
      exact Subtype.ext (by linarith)
  intro s hs t ht he
  by_cases hs' : (s : ℝ) ≤ 1 / 2 <;> by_cases ht' : (t : ℝ) ≤ 1 / 2
  · exact hleft s t hs' ht' he
  · exact hmix s t hs' (le_of_not_ge ht') ht he
  · exact (hmix t s ht' (le_of_not_ge hs') hs he.symm).symm
  · exact hright s t (le_of_not_ge hs') (le_of_not_ge ht') he

variable {X : GenusTwo}

private def firstArc (c : SimpleGeodesic X.val) (o r : ℝ) :
    Path (c.periodicExtension o) (c.periodicExtension (o + r)) where
  toFun := cuffLeg c o r
  continuous_toFun := (cuff_periodic_continuous c).comp
    (continuous_const.add (continuous_const.mul continuous_subtypeVal))
  source' := by change c.periodicExtension (o + r * 0) = _; rw [mul_zero, add_zero]
  target' := by change c.periodicExtension (o + r * 1) = _; rw [mul_one]

private def secondArc (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o r : ℝ)
    (hend : c.periodicExtension (o + r) = h.ι (c.periodicExtension o)) :
    Path (c.periodicExtension (o + r)) (c.periodicExtension o) where
  toFun t := h.ι (cuffLeg c o r t)
  continuous_toFun := (continuous_involution h).comp (firstArc c o r).continuous
  source' := by
    change h.ι (firstArc c o r 0) = _
    rw [(firstArc c o r).source, hend]
  target' := by
    change h.ι (firstArc c o r 1) = _
    rw [(firstArc c o r).target, hend, h.ι_invol]

/-- The oriented free-loop representative used by the simple surgery. -/
@[no_expose] def cuffSplice (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o r : ℝ)
    (hend : c.periodicExtension (o + r) = h.ι (c.periodicExtension o)) :
    Path (c.periodicExtension o) (c.periodicExtension o) :=
  (firstArc c o r).trans (secondArc h c o r hend)

/-- The chosen opposite-endpoint intersections give an embedded splice. -/
theorem cuffSplice_injOn (h : Hyperelliptic X) (c : SimpleGeodesic X.val) {o r : ℝ}
    (hend : c.periodicExtension (o + r) = h.ι (c.periodicExtension o))
    (hi : Function.Injective (cuffLeg c o r))
    (hcross : ∀ s t : unitInterval, cuffLeg c o r s = h.ι (cuffLeg c o r t) →
      (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    InjOn (cuffSplice h c o r hend) {t : unitInterval | (t : ℝ) < 1} := by
  unfold cuffSplice
  exact trans_injOn_of_opposite_ends (firstArc c o r) (secondArc h c o r hend)
    hi (h.ι.injective.comp hi) hcross

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryEmbedded

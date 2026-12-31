/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.PeriodCircle
import Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.PeriodReparam

open Set Topology Function
open PeakMarkedChart.PeriodCircle
open PaperSkeleton.BersDraft.CutTopologyAngularLift
open scoped unitInterval

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {x : Y}

/-- Embedded periods of the same marked trace differ by an interval
homeomorphism. Its endpoints record the direction of traversal. -/
theorem exists_reparam (p q : Path x x) (hp : InjOn p {t | (t : ℝ) < 1})
    (hq : InjOn q {t | (t : ℝ) < 1}) (hr : range q = range p) :
    ∃ e : unitInterval ≃ₜ unitInterval, (∀ t, p (e t) = q t) ∧
      ((e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0)) := by
  let H := periodHomeomorph p hp
  have hm (t : unitInterval) : q t ∈ range p := hr.subset (mem_range_self t)
  let a : C(unitInterval, UnitAddCircle) :=
    ⟨fun t => H.symm ⟨q t, hm t⟩, H.symm.continuous.comp (q.continuous.subtype_mk hm)⟩
  have ha₁ : a 1 = a 0 :=
    congrArg H.symm (Subtype.ext (q.target.trans q.source.symm))
  have hai : InjOn a {t | (t : ℝ) < 1} := by
    intro s hs t ht he
    exact hq hs ht (congrArg Subtype.val (H.symm.injective he))
  have ha₀ : a 0 = AnnularSlit.angle 0 := by
    apply H.injective
    change H (H.symm ⟨q 0, hm 0⟩) = _
    rw [H.apply_symm_apply]
    apply Subtype.ext
    exact q.source.trans (p.source.symm.trans (periodHomeomorph_angle p hp 0).symm)
  obtain ⟨f, n, hf, hn, hsign⟩ := exists_unit_lift a ha₁ hai
  have hdiff : |f 1 - f 0| = 1 := by
    rw [hn, add_sub_cancel_left]
    rcases hsign with rfl | rfl <;> norm_num
  have hne : f 1 ≠ f 0 := fun h => by rw [h, sub_self, abs_zero] at hdiff; exact zero_ne_one hdiff
  have hfi : Injective f := by
    intro s t h
    have he : a s = a t :=
      (hf s).symm.trans ((congrArg (fun z : ℝ => (z : UnitAddCircle)) h).trans (hf t))
    have hqst : q s = q t := congrArg Subtype.val (H.symm.injective he)
    rcases (AnnularSlit.angle_eq_iff s t).mp ((path_eq_iff q hq s t).mp hqst) with hs | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · exact (hne h.symm).elim
    · exact (hne h).elim
  let lo := min (f 0) (f 1)
  let hi := max (f 0) (f 1)
  have hspan : hi - lo = 1 := by
    rcases le_total (f 0) (f 1) with h | h
    · simpa only [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)] using hdiff
    · have hh := abs_of_nonpos (sub_nonpos.mpr h)
      rw [hh] at hdiff
      dsimp only [hi, lo]
      rw [min_eq_right h, max_eq_left h]
      linarith
  have hbounds (t : unitInterval) : lo ≤ f t ∧ f t ≤ hi := by
    have h₀ : (0 : unitInterval) ≤ t := t.property.1
    have h₁ : t ≤ (1 : unitInterval) := t.property.2
    rcases f.continuous.strictMono_of_inj_boundedOrder' hfi with h | h
    · exact ⟨(min_le_left _ _).trans (h.monotone h₀), (h.monotone h₁).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (h.antitone h₁), (h.antitone h₀).trans (le_max_left _ _)⟩
  let g (t : unitInterval) : unitInterval :=
    ⟨f t - lo, sub_nonneg.mpr (hbounds t).1,
      (sub_le_sub_right (hbounds t).2 lo).trans hspan.le⟩
  have hgc : Continuous g := (f.continuous.sub continuous_const).subtype_mk _
  have hgi : Injective g := by
    intro s t h
    apply hfi
    have he : f s - lo = f t - lo := congrArg (fun z : unitInterval => z.val) h
    linarith only [he]
  have hends : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0) := by
    rcases le_total (f 0) (f 1) with h | h
    · left
      refine ⟨Subtype.ext (sub_eq_zero.mpr (min_eq_left h).symm), Subtype.ext ?_⟩
      exact (congrArg (fun z : ℝ => z - lo) (max_eq_right h)).symm.trans hspan
    · right
      refine ⟨Subtype.ext ?_, Subtype.ext (sub_eq_zero.mpr (min_eq_right h).symm)⟩
      exact (congrArg (fun z : ℝ => z - lo) (max_eq_left h)).symm.trans hspan
  have hgs : Surjective g := by
    intro t
    have hmem : t ∈ Icc (0 : unitInterval) 1 := ⟨t.property.1, t.property.2⟩
    rcases hends with h | h
    · exact intermediate_value_univ (0 : unitInterval) 1 hgc (by rwa [h.1, h.2])
    · exact intermediate_value_univ (1 : unitInterval) 0 hgc (by rwa [h.2, h.1])
  let e := (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hgs.range_eq).trans (Homeomorph.Set.univ _))
  refine ⟨e, ?_, hends⟩
  intro t
  have hzero : (lo : UnitAddCircle) = 0 := by
    rcases le_total (f 0) (f 1) with h | h
    · rw [show lo = f 0 from min_eq_left h, hf, ha₀] <;> rfl
    · rw [show lo = f 1 from min_eq_right h, hf, ha₁, ha₀] <;> rfl
  have hangle : AnnularSlit.angle (g t) = a t := by
    change ((f t - lo : ℝ) : UnitAddCircle) = a t
    rw [AddCircle.coe_sub, hzero, sub_zero, hf]
  change p (g t) = q t
  rw [← periodHomeomorph_angle p hp, hangle]
  exact congrArg Subtype.val (H.apply_symm_apply ⟨q t, hm t⟩)

end Bolza.PeakMarkedChart.PeriodReparam

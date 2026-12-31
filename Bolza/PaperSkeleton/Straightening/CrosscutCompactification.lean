/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Topology.ContinuousMap.Interval
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutCompactification

open Filter Set
open scoped Topology

private abbrev time := (orderIsoIooNegOneOne ℝ).symm

private def reparametrize (t : unitInterval) : Icc (-1 : ℝ) 1 :=
  ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

private theorem reparametrize_continuous : Continuous reparametrize := by
  apply Continuous.subtype_mk
  exact ((continuous_const : Continuous (fun _ : unitInterval => (2 : ℝ))).mul
    continuous_subtypeVal).sub continuous_const

/-- Add the two limiting endpoints to a real curve, with its open part still
parametrized by an order isomorphism onto the real line. -/
theorem exists_compactification_image (F : C(ℝ, ℂ)) {a b : ℂ}
    (ha : Tendsto F atBot (𝓝 a)) (hb : Tendsto F atTop (𝓝 b)) :
    ∃ A : C(unitInterval, ℂ), A 0 = a ∧ A 1 = b ∧
      (Function.Injective F → Set.InjOn A (Ioo (0 : unitInterval) 1)) ∧
      A '' Ioo (0 : unitInterval) 1 = range F := by
  let f (r : ℝ) := if h : r ∈ Ioo (-1 : ℝ) 1 then F (time ⟨r, h⟩) else 0
  have hneg : (-1 : ℝ) < 1 := by norm_num
  have heq (r : Ioo (-1 : ℝ) 1) : f r = F (time r) := dif_pos r.property
  have hc : ContinuousOn f (Ioo (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp time.continuous).congr (fun r => (heq r).symm)
  have hfa : Tendsto f (𝓝[>] (-1)) (𝓝 a) :=
    (tendsto_comp_coe_Ioo_atBot hneg).mp ((ha.comp time.tendsto_atBot).congr fun r => (heq r).symm)
  have hfb : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 b) :=
    (tendsto_comp_coe_Ioo_atTop hneg).mp ((hb.comp time.tendsto_atTop).congr fun r => (heq r).symm)
  let E := extendFrom (Ioo (-1 : ℝ) 1) f
  have hE : ContinuousOn E (Icc (-1 : ℝ) 1) :=
    continuousOn_Icc_extendFrom_Ioo hc hfa hfb
  let A : C(unitInterval, ℂ) := ⟨fun t => E (reparametrize t),
    hE.domRestrict.comp reparametrize_continuous⟩
  have hformula (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
      ∃ h : 2 * (t : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1, A t = F (time ⟨_, h⟩) := by
    have ht₀ : (0 : ℝ) < (t : ℝ) := ht.1
    have ht₁ : (t : ℝ) < 1 := ht.2
    have hr : 2 * (t : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨hr, (extendFrom_extends hc _ hr).trans (heq ⟨_, hr⟩)⟩
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · change E (2 * (0 : ℝ) - 1) = a
    rw [show (2 * (0 : ℝ) - 1) = -1 by ring]
    exact eq_lim_at_left_extendFrom_Ioo hneg hfa
  · change E (2 * (1 : ℝ) - 1) = b
    rw [show (2 * (1 : ℝ) - 1) = 1 by ring]
    exact eq_lim_at_right_extendFrom_Ioo hneg hfb
  · intro hinj s hs t ht he
    obtain ⟨_, hs'⟩ := hformula s hs
    obtain ⟨_, ht'⟩ := hformula t ht
    have h := congrArg Subtype.val (time.injective (hinj (hs'.symm.trans (he.trans ht'))))
    apply Subtype.ext
    change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at h
    linarith
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨hr, he⟩ := hformula t ht
      exact ⟨time ⟨_, hr⟩, he.symm⟩
    · rintro _ ⟨r, rfl⟩
      obtain ⟨q, hq⟩ := time.surjective r
      let t : unitInterval := ⟨((q : ℝ) + 1) / 2,
        ⟨by linarith [q.property.1], by linarith [q.property.2]⟩⟩
      have ht : t ∈ Ioo (0 : unitInterval) 1 :=
        ⟨show (0 : ℝ) < ((q : ℝ) + 1) / 2 by linarith [q.property.1],
         show ((q : ℝ) + 1) / 2 < 1 by linarith [q.property.2]⟩
      obtain ⟨hq', he⟩ := hformula t ht
      have he' : (⟨2 * (t : ℝ) - 1, hq'⟩ : Ioo (-1 : ℝ) 1) = q := by
        apply Subtype.ext
        change 2 * (((q : ℝ) + 1) / 2) - 1 = q
        ring
      exact ⟨t, ht, he.trans (congrArg F ((congrArg time he').trans hq))⟩

/-- Keep the open-parameter inclusion for callers that only need to recover
an original point of the real curve. -/
theorem exists_compactification (F : C(ℝ, ℂ)) {a b : ℂ}
    (ha : Tendsto F atBot (𝓝 a)) (hb : Tendsto F atTop (𝓝 b)) :
    ∃ A : C(unitInterval, ℂ), A 0 = a ∧ A 1 = b ∧
      (Function.Injective F → Set.InjOn A (Ioo (0 : unitInterval) 1)) ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → A t ∈ range F := by
  obtain ⟨A, h₀, h₁, hi, hImage⟩ := exists_compactification_image F ha hb
  refine ⟨A, h₀, h₁, hi, fun t ht₀ ht₁ => ?_⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1) ht₀.symm,
     lt_of_le_of_ne (show t ≤ (1 : unitInterval) from t.property.2) ht₁⟩
  rw [← hImage]
  exact mem_image_of_mem A ht

end Bolza.PaperSkeleton.Straightening.CrosscutCompactification

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ReferenceArcContacts
public import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ReferencePathJoin

open Set Topology Metric ReferenceArcContacts

variable {Y : Type*} [TopologicalSpace Y]

def affineParameter (a b : Parameter) (h : a ≤ b) (t : unitInterval) : Parameter :=
  let d := b.val - a.val
  have hd : 0 ≤ d := sub_nonneg.mpr h
  have ht : d * (t : ℝ) ≤ d := mul_le_of_le_one_right hd t.property.2
  ⟨a.val + d * (t : ℝ), by
    constructor
    · linarith [a.property.1, mul_nonneg hd t.property.1]
    · linarith [b.property.2]⟩

theorem affineParameter_bounds (a b : Parameter) (h : a ≤ b) (t : unitInterval) :
    a ≤ affineParameter a b h t ∧ affineParameter a b h t ≤ b := by
  have hd : 0 ≤ b.val - a.val := sub_nonneg.mpr h
  change a.val ≤ a.val + (b.val - a.val) * t.val ∧ a.val + (b.val - a.val) * t.val ≤ b.val
  exact ⟨le_add_of_nonneg_right (mul_nonneg hd t.property.1), by
    linarith [mul_le_of_le_one_right hd t.property.2]⟩

theorem affineParameter_injective (a b : Parameter) (h : a < b) :
    Function.Injective (affineParameter a b h.le) := by
  intro s t hst
  have he : a.val + (b.val - a.val) * s.val = a.val + (b.val - a.val) * t.val :=
    congrArg Subtype.val hst
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt h)) (add_left_cancel he))

theorem affineParameter_zero (a b : Parameter) (h : a ≤ b) : affineParameter a b h 0 = a := by
  apply Subtype.ext
  change a.val + (b.val - a.val) * 0 = a.val
  simp

theorem affineParameter_one (a b : Parameter) (h : a ≤ b) : affineParameter a b h 1 = b := by
  apply Subtype.ext
  change a.val + (b.val - a.val) * 1 = b.val
  ring

def middlePath (γ : C(Parameter, Y)) (a b : Parameter) (h : a ≤ b) : Path (γ a) (γ b) where
  toFun t := γ (affineParameter a b h t)
  continuous_toFun :=
    γ.continuous.comp ((continuous_const.add (continuous_const.mul continuous_subtypeVal)).subtype_mk _)
  source' := congrArg γ (affineParameter_zero a b h)
  target' := congrArg γ (affineParameter_one a b h)

theorem middlePath_apply (γ : C(Parameter, Y)) (a b : Parameter) (h : a ≤ b) (t : unitInterval) :
    middlePath γ a b h t = γ (affineParameter a b h t) := rfl

theorem middlePath_injective (γ : C(Parameter, Y)) (hγ : Function.Injective γ)
    (a b : Parameter) (h : a < b) : Function.Injective (middlePath γ a b h.le) :=
  hγ.comp (affineParameter_injective a b h)

/-- Two embedded paths concatenate to an embedded parametrization if
their only common point is their shared endpoint. -/
theorem trans_injective {x y z : Y} (p : Path x y) (q : Path y z)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ w, w ∈ range p → w ∈ range q → w = y) :
    Function.Injective (p.trans q) := by
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with hs ht
  · have h := congrArg Subtype.val (hp he)
    apply Subtype.ext
    change 2 * s.val = 2 * t.val at h
    linarith
  · obtain ⟨s', t', hps, hqt, he'⟩ :
        ∃ s' t' : unitInterval, s'.val = 2 * s.val ∧ t'.val = 2 * t.val - 1 ∧ p s' = q t' :=
      ⟨_, _, rfl, rfl, he⟩
    have hpy := hmeet (p s') (mem_range_self s') ⟨t', he'.symm⟩
    have hs' := congrArg Subtype.val (hp (hpy.trans p.target.symm))
    have ht' := congrArg Subtype.val (hq (he'.symm.trans (hpy.trans q.source.symm)))
    change s'.val = 1 at hs'
    change t'.val = 0 at ht'
    apply Subtype.ext
    linarith
  · obtain ⟨s', t', hqs, hpt, he'⟩ :
        ∃ s' t' : unitInterval, s'.val = 2 * s.val - 1 ∧ t'.val = 2 * t.val ∧ q s' = p t' :=
      ⟨_, _, rfl, rfl, he⟩
    have hpy := hmeet (p t') (mem_range_self t') ⟨s', he'⟩
    have hs' := congrArg Subtype.val (hq (he'.trans (hpy.trans q.source.symm)))
    have ht' := congrArg Subtype.val (hp (hpy.trans p.target.symm))
    change s'.val = 0 at hs'
    change t'.val = 1 at ht'
    apply Subtype.ext
    linarith
  · have h := congrArg Subtype.val (hq he)
    apply Subtype.ext
    change 2 * s.val - 1 = 2 * t.val - 1 at h
    linarith

end Bolza.PaperSkeleton.MetricPants.ReferencePathJoin

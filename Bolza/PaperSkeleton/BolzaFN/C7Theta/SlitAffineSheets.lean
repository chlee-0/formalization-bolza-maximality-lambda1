/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineDomain
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineSheets

open Set Topology Complex
open SlitAffineDomain (domain)
open GluedCurve (Affine)

def affineOver : Set Affine := {p | p.val.1 ∈ domain}

private def signs : Set ℂ := {1, -1}

private def sign (b : Bool) : signs :=
  ⟨if b then 1 else -1, by cases b <;> simp [signs]⟩

private theorem sign_bijective : Function.Bijective sign := by
  constructor
  · intro b c he
    cases b <;> cases c
    · rfl
    · have hs : (-1 : ℂ) = 1 := congrArg Subtype.val he
      exact False.elim ((by norm_num : (-1 : ℂ) ≠ 1) hs)
    · have hs : (1 : ℂ) = -1 := congrArg Subtype.val he
      exact False.elim ((by norm_num : (1 : ℂ) ≠ -1) hs)
    · rfl
  · intro a
    have ha : a.val = 1 ∨ a.val = -1 := by simpa only [signs, mem_insert_iff, mem_singleton_iff] using a.property
    rcases ha with ha | ha
    · exact ⟨true, Subtype.ext ha.symm⟩
    · exact ⟨false, Subtype.ext ha.symm⟩

private def signHomeomorph : Bool ≃ₜ signs := by
  letI marksDiscrete : DiscreteTopology signs := isDiscrete_iff_discreteTopology.mp
    (show IsDiscrete signs from ((finite_singleton (-1 : ℂ)).insert 1).isDiscrete)
  exact ⟨Equiv.ofBijective sign sign_bijective, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩

private theorem sign_sq (b : Bool) : (signHomeomorph b).val ^ 2 = 1 := by
  change (sign b).val ^ 2 = 1
  cases b <;> norm_num [sign]

/-- Divide by the continuous root to label the two actual affine sheets.
The ratio has values in the discrete two-point set of signs. -/
theorem trivialization_of_square_root (r : ℂ → ℂ) (hrc : ContinuousOn r domain)
    (hr : ∀ z ∈ domain, r z ≠ 0 ∧ r z ^ 2 = z ^ 5 - z) :
    ∃ E : affineOver ≃ₜ (domain × Bool), ∀ p : affineOver, (E p).1.val = p.val.val.1 := by
  let x (p : affineOver) : domain := ⟨p.val.val.1, p.property⟩
  let y (p : affineOver) : ℂ := p.val.val.2
  have hx : Continuous x := (continuous_fst.comp (continuous_subtypeVal.comp
    continuous_subtypeVal)).subtype_mk _
  have hy : Continuous y := continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hrc' : Continuous (fun z : domain => r z.val) :=
    continuousOn_iff_continuous_restrict.mp hrc
  have hsq (p : affineOver) : y p ^ 2 = r (x p).val ^ 2 :=
    p.val.property.trans (hr (x p).val (x p).property).2.symm
  let q (p : affineOver) : signs := ⟨y p / r (x p).val, by
    have hs : (y p / r (x p).val) ^ 2 = (1 : ℂ) ^ 2 := by
      rw [div_pow, hsq, div_self (pow_ne_zero _ (hr _ (x p).property).1), one_pow]
    simpa only [signs, mem_insert_iff, mem_singleton_iff] using sq_eq_sq_iff_eq_or_eq_neg.mp hs⟩
  have hq : Continuous q := (hy.div (hrc'.comp hx) (fun p => (hr _ (x p).property).1)).subtype_mk _
  let toSheet (p : affineOver) : domain × Bool := (x p, signHomeomorph.symm (q p))
  let height (p : domain × Bool) : ℂ := (signHomeomorph p.2).val * r p.1.val
  have hh : Continuous height :=
    (continuous_subtypeVal.comp (signHomeomorph.continuous.comp continuous_snd)).mul
      (hrc'.comp continuous_fst)
  let fromSheet (p : domain × Bool) : affineOver :=
    ⟨⟨(p.1.val, height p), by
      change ((signHomeomorph p.2).val * r p.1.val) ^ 2 = p.1.val ^ 5 - p.1.val
      rw [mul_pow, sign_sq, one_mul, (hr _ p.1.property).2]⟩, p.1.property⟩
  have hfrom : Continuous fromSheet :=
    (((continuous_subtypeVal.comp continuous_fst).prodMk hh).subtype_mk _).subtype_mk _
  let E : affineOver ≃ₜ (domain × Bool) :=
    { toFun := toSheet
      invFun := fromSheet
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        · change (signHomeomorph (signHomeomorph.symm (q p))).val * r (x p).val = y p
          rw [Homeomorph.apply_symm_apply]
          exact div_mul_cancel₀ _ (hr _ (x p).property).1
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · rfl
        · change signHomeomorph.symm (q (fromSheet p)) = p.2
          apply signHomeomorph.injective
          rw [Homeomorph.apply_symm_apply]
          apply Subtype.ext
          change (signHomeomorph p.2).val * r p.1.val / r p.1.val = _
          exact mul_div_cancel_right₀ _ (hr _ p.1.property).1
      continuous_toFun := hx.prodMk (signHomeomorph.symm.continuous.comp hq)
      continuous_invFun := hfrom }
  exact ⟨E, fun _ => rfl⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineSheets

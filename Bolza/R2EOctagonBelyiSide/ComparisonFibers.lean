/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CommonBase
public import Bolza.R2CCyclicCoverIdentification
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

/-! Finite fibers and finite sets of marked points on the two actual quotients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.ComparisonFibers

open Set GluedCurve
open Bolza.R2EOctagonBelyiSide.Action (XOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.CommonBase (regularInclusion regularInclusion_bijective)
open Bolza.R2CCyclicCoverIdentification (betaC betaC_first betaC_infinity baseInclusion)

theorem curve_regular_values : range baseInclusion = branchValuesᶜ := by
  ext b
  constructor
  · rintro ⟨z, rfl⟩
    exact (regularInclusion z).property
  · intro hb
    obtain ⟨z, hz⟩ := regularInclusion_bijective.2 ⟨b, hb⟩
    exact ⟨z, congrArg Subtype.val hz⟩

theorem octagon_finite_fiber (N : Normalization) (b : OnePoint ℂ) :
    (betaOct N ⁻¹' {b}).Finite := by
  by_cases hb : b ∈ branchValues
  · simp only [branchValues, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl
    · rw [betaOct_zero_fiber]
      exact finite_singleton _
    · rw [betaOct_one_fiber]
      exact finite_range _
    · rw [betaOct_infty_fiber]
      exact finite_singleton _
  · obtain ⟨e⟩ := betaOct_regular_fiber_eight N b hb
    exact finite_coe_iff.mp (Finite.of_injective e e.injective)

private theorem finite_power_roots {n : ℕ} (hn : 0 < n) (c : ℂ) :
    {z : ℂ | z ^ n = c}.Finite := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C c
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn c
  refine (p.roots.toFinset.finite_toSet).subset ?_
  intro z hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
  change p.eval z = 0
  change z ^ n = c at hz
  simpa only [p, Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C, sub_eq_zero] using hz

private theorem affine_finite_fiber (b : ℂ) :
    {a : Affine | a.val.1 ^ 4 = b}.Finite := by
  let xs : Set ℂ := {x | x ^ 4 = b}
  let ys (x : ℂ) : Set ℂ := {y | y ^ 2 = x ^ 5 - x}
  let ps : Set (ℂ × ℂ) := ⋃ x ∈ xs, (fun y : ℂ => (x, y)) '' ys x
  have hxs : xs.Finite := finite_power_roots (by norm_num) b
  have hys (x : ℂ) : (ys x).Finite := finite_power_roots (by norm_num) _
  have hps : ps.Finite := hxs.biUnion (fun x _ => (hys x).image _)
  refine (hps.preimage Subtype.val_injective.injOn).subset ?_
  intro a ha
  exact mem_iUnion.2 ⟨a.val.1, mem_iUnion.2 ⟨ha, ⟨a.val.2, a.property, rfl⟩⟩⟩

theorem curve_finite_fiber (b : OnePoint ℂ) : (betaC ⁻¹' {b}).Finite := by
  by_cases hb : b = OnePoint.infty
  · subst b
    refine (finite_singleton infinity).subset ?_
    intro p hp
    change betaC p = OnePoint.infty at hp
    rcases point_cases p with ⟨a, rfl⟩ | rfl
    · exact (OnePoint.coe_ne_infty _ ((betaC_first a).symm.trans hp)).elim
    · exact mem_singleton _
  · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hb
    refine ((affine_finite_fiber w).image (inclusion false)).subset ?_
    intro p hp
    change betaC p = (w : OnePoint ℂ) at hp
    rcases point_cases p with ⟨a, rfl⟩ | rfl
    · exact ⟨a, OnePoint.coe_eq_coe.mp ((betaC_first a).symm.trans hp), rfl⟩
    · exact (OnePoint.coe_ne_infty w (hp.symm.trans betaC_infinity)).elim

theorem finite_preimage_branchValues {X : Type*} {f : X → OnePoint ℂ}
    (hf : ∀ b, (f ⁻¹' {b}).Finite) : (f ⁻¹' branchValues).Finite := by
  convert ((hf ((0 : ℂ) : OnePoint ℂ)).union
    ((hf ((1 : ℂ) : OnePoint ℂ)).union (hf OnePoint.infty))) using 1
  ext x
  simp only [branchValues, mem_preimage, mem_union, mem_insert_iff, mem_singleton_iff]

end Bolza.R2EOctagonBelyiSide.ComparisonFibers

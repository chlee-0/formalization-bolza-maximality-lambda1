/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartOctahedralRamification
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The ordinary fibers of the literal octahedral invariant are the simple
roots of its degree-24 fiber polynomial. Simplicity uses the existing
derivative of the face argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryInvariantRoots

open Filter Topology Polynomial
open Bolza.ThinPartOctahedralRamification (D face edge face_hasDerivAt edge_eq_one_sub_face)
open Bolza.ThinPartVertexDensityFactor (A B E)

def numerator : ℂ[X] := X ^ 8 + (C 14 * X ^ 4 + 1)
def denominator : ℂ[X] := X ^ 4 * (C 108 * (X ^ 4 - 1) ^ 4)

def fiberPolynomial (t : ℂ) : ℂ[X] := numerator ^ 3 - C t * denominator

private theorem eval_denominator (z : ℂ) : denominator.eval z = D z := by
  simp [denominator, D, E]

theorem eval_fiberPolynomial (t z : ℂ) :
    (fiberPolynomial t).eval z = A z ^ 3 - t * D z := by
  simp [fiberPolynomial, numerator, eval_denominator, A, add_assoc]

private theorem degree_numerator : numerator.natDegree = 8 := by
  have h : (C (14 : ℂ) * X ^ 4 + 1).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) (by simp)
  unfold numerator
  rw [natDegree_add_eq_left_of_natDegree_lt (h.trans_lt (by simp)), natDegree_X_pow]

private theorem degree_denominator_le : denominator.natDegree ≤ 20 := by
  have hsub : ((X : ℂ[X]) ^ 4 - 1).natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hpow : (((X : ℂ[X]) ^ 4 - 1) ^ 4).natDegree ≤ 16 :=
    natDegree_pow_le_of_le 4 hsub
  unfold denominator
  exact natDegree_mul_le_of_le (by simp : ((X : ℂ[X]) ^ 4).natDegree ≤ 4)
    ((natDegree_C_mul_le _ _).trans hpow)

theorem fiberPolynomial_degree (t : ℂ) : (fiberPolynomial t).natDegree = 24 := by
  have hn : (numerator ^ 3).natDegree = 24 := by rw [natDegree_pow, degree_numerator]
  have hd : (C t * denominator).natDegree < (numerator ^ 3).natDegree := by
    rw [hn]
    exact (natDegree_C_mul_le _ _).trans_lt (degree_denominator_le.trans_lt (by norm_num))
  rw [fiberPolynomial, natDegree_sub_eq_left_of_natDegree_lt hd, hn]

private theorem fiberPolynomial_ne_zero (t : ℂ) : fiberPolynomial t ≠ 0 := by
  intro h
  have hn := fiberPolynomial_degree t
  rw [h, natDegree_zero] at hn
  norm_num at hn

theorem root_not_branch {t z : ℂ} (h : (fiberPolynomial t).IsRoot z) :
    z ≠ 0 ∧ z ^ 4 ≠ 1 := by
  change (fiberPolynomial t).eval z = 0 at h
  rw [eval_fiberPolynomial] at h
  constructor
  · intro hz
    subst z
    norm_num [A, D, E] at h
  · intro h4
    have h8 : z ^ 8 = 1 := by rw [show z ^ 8 = (z ^ 4) ^ 2 by ring, h4, one_pow]
    norm_num [A, D, E, h4, h8] at h

theorem denominator_ne_zero {z : ℂ} (hz : z ≠ 0) (h4 : z ^ 4 ≠ 1) : D z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hz)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr h4)))

theorem root_iff_face {t z : ℂ} :
    (fiberPolynomial t).IsRoot z ↔ D z ≠ 0 ∧ face z = t := by
  constructor
  · intro h
    have hn := root_not_branch h
    have hD := denominator_ne_zero hn.1 hn.2
    refine ⟨hD, (div_eq_iff hD).mpr ?_⟩
    change (fiberPolynomial t).eval z = 0 at h
    rw [eval_fiberPolynomial] at h
    exact sub_eq_zero.mp h
  · rintro ⟨hD, h⟩
    change (fiberPolynomial t).eval z = 0
    rw [eval_fiberPolynomial]
    exact sub_eq_zero.mpr ((div_eq_iff hD).mp h)

private theorem derivative_at_root {t z : ℂ} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hz : (fiberPolynomial t).IsRoot z) :
    (fiberPolynomial t).derivative.eval z ≠ 0 := by
  obtain ⟨hz0, hz4⟩ := root_not_branch hz
  obtain ⟨hD, hval⟩ := root_iff_face.mp hz
  have hA : A z ≠ 0 := by
    intro he
    apply h0
    rw [← hval, face, he, zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_div]
  have hB : B z ≠ 0 := by
    intro he
    apply h1
    have h := edge_eq_one_sub_face hD
    rw [edge, he, zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div, hval] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hface := face_hasDerivAt hz0 hz4
  have hD' := denominator.hasDerivAt z
  simp only [eval_denominator] at hD'
  have hp := (hface.sub_const t).mul hD'
  simp only [hval, sub_self, zero_mul, add_zero] at hp
  have he : (fiberPolynomial t).eval =ᶠ[𝓝 z] fun w => (face w - t) * D w := by
    filter_upwards [hD'.continuousAt.eventually_ne hD] with w hw
    rw [eval_fiberPolynomial, sub_mul, face, div_mul_cancel₀ _ hw]
  have hp' : HasDerivAt (fun w => (face w - t) * D w) _ z := hp
  rw [← ((fiberPolynomial t).hasDerivAt z).deriv, he.deriv_eq, hp'.deriv]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ hA) hB)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz0))
      (pow_ne_zero _ (sub_ne_zero.mpr hz4)))) hD

private theorem roots_nodup (t : ℂ) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (fiberPolynomial t).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_cases hz : (fiberPolynomial t).IsRoot z
  · have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity (fiberPolynomial t) z
    rw [rootMultiplicity_eq_zero (derivative_at_root h0 h1 hz)] at h
    omega
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le 1

abbrev SphereFiber (t : ℂ) := {z : ℂ // (fiberPolynomial t).IsRoot z}

theorem sphereFiber_card (t : ℂ) (h0 : t ≠ 0) (h1 : t ≠ 1) : Nat.card (SphereFiber t) = 24 := by
  classical
  let roots := (fiberPolynomial t).roots.toFinset
  let equiv : SphereFiber t ≃ ↥roots :=
    Equiv.subtypeEquivRight fun z => by
      change _ ↔ z ∈ (fiberPolynomial t).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (fiberPolynomial_ne_zero t)]
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (fiberPolynomial t).roots.toFinset.card = 24
  rw [Multiset.toFinset_card_of_nodup (roots_nodup t h0 h1),
    ← (IsAlgClosed.splits (fiberPolynomial t)).natDegree_eq_card_roots, fiberPolynomial_degree]

end Bolza.SpectralTrace.BolzaTriangleGeometryInvariantRoots

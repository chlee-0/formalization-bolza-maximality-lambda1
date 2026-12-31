/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryInvariantRoots
public import Bolza.BranchProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The literal octahedral face argument on the whole one-point sphere. Its
value at a pole is infinity. At a pole the existing vertex argument is
the reciprocal coordinate used to check continuity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryInvariant

open Set Filter Topology GluedCurve
open Bolza.BranchProjection (branch inversion inversion_coe inversion_infty)
open Bolza.SpectralTrace.BolzaTriangleGeometryInvariantRoots (denominator_ne_zero)
open Bolza.ThinPartOctahedralRamification (D face vertex)
open Bolza.ThinPartVertexDensityFactor (A E)

/-- The spherical invariant with marked values 0, 1, infinity at faces,
edges and vertices respectively. -/
def sphereInvariant : OnePoint ℂ → OnePoint ℂ := by
  classical
  intro p
  induction p using OnePoint.rec with
  | infty => exact OnePoint.infty
  | coe z => exact if D z = 0 then OnePoint.infty else (face z : OnePoint ℂ)

@[simp] theorem sphereInvariant_infty : sphereInvariant OnePoint.infty = OnePoint.infty := rfl

theorem sphereInvariant_at_pole {z : ℂ} (hD : D z = 0) :
    sphereInvariant (z : OnePoint ℂ) = OnePoint.infty := by
  unfold sphereInvariant
  exact if_pos hD

theorem sphereInvariant_at_finite {z : ℂ} (hD : D z ≠ 0) :
    sphereInvariant (z : OnePoint ℂ) = (face z : OnePoint ℂ) := by
  unfold sphereInvariant
  exact if_neg hD

theorem A_ne_of_D_zero {z : ℂ} (hD : D z = 0) : A z ≠ 0 := by
  by_cases hz : z = 0
  · simp [hz, A]
  by_cases h4 : z ^ 4 = 1
  · have h8 : z ^ 8 = 1 := by rw [show z ^ 8 = (z ^ 4) ^ 2 by ring, h4, one_pow]
    norm_num [A, h4, h8]
  exact False.elim (denominator_ne_zero hz h4 hD)

/-- In the reciprocal target chart this is the existing vertex argument. -/
theorem sphereInvariant_eq_reciprocal_vertex {z : ℂ} (hA : A z ≠ 0) :
    sphereInvariant (z : OnePoint ℂ) = inversion (vertex z : OnePoint ℂ) := by
  by_cases hD : D z = 0
  · have hv : vertex z = 0 := by simp [vertex, hD]
    rw [sphereInvariant_at_pole hD, hv, inversion_coe, if_pos rfl]
  · have hv : vertex z ≠ 0 := div_ne_zero hD (pow_ne_zero _ hA)
    rw [sphereInvariant_at_finite hD, inversion_coe, if_neg hv]
    congr 1
    simp only [vertex, face, one_div, inv_div]

private theorem numerator_inversion {z : ℂ} (hz : z ≠ 0) :
    z ^ 8 * A z⁻¹ = A z := by
  unfold A
  simp only [inv_pow]
  field_simp [hz] <;> ring

private theorem denominator_inversion {z : ℂ} (hz : z ≠ 0) :
    z ^ 24 * D z⁻¹ = D z := by
  unfold D E
  simp only [inv_pow]
  field_simp [hz] <;> ring

theorem sphereInvariant_inversion (p : OnePoint ℂ) :
    sphereInvariant (inversion p) = sphereInvariant p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [inversion_infty, sphereInvariant_at_pole (by norm_num [D]), sphereInvariant_infty]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      rw [inversion_coe, if_pos rfl, sphereInvariant_infty,
        sphereInvariant_at_pole (by norm_num [D])]
    rw [inversion_coe, if_neg hz, one_div]
    have hD := denominator_inversion hz
    by_cases hd : D z = 0
    · have hrec : D z⁻¹ = 0 :=
        (mul_eq_zero.mp (hD.trans hd)).resolve_left (pow_ne_zero _ hz)
      rw [sphereInvariant_at_pole hrec, sphereInvariant_at_pole hd]
    · have hrec : D z⁻¹ ≠ 0 := by
        intro he
        apply hd
        rw [← hD, he, mul_zero]
      rw [sphereInvariant_at_finite hrec, sphereInvariant_at_finite hd]
      apply congrArg (fun w : ℂ => (w : OnePoint ℂ))
      unfold face
      apply (div_eq_div_iff hrec hd).mpr
      rw [← hD, ← numerator_inversion hz, mul_pow, ← pow_mul]
      ring

theorem D_continuous : Continuous D := by
  unfold D E
  fun_prop

private theorem A_continuous : Continuous A := by
  unfold A
  fun_prop

private theorem sphereInvariant_continuousAt_coe (z : ℂ) :
    ContinuousAt sphereInvariant (z : OnePoint ℂ) := by
  apply OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp
  by_cases hD : D z = 0
  · have hA := A_ne_of_D_zero hD
    have hc : ContinuousAt vertex z :=
      D_continuous.continuousAt.div (A_continuous.continuousAt.pow 3) (pow_ne_zero _ hA)
    have he : (fun w : ℂ => sphereInvariant (w : OnePoint ℂ)) =ᶠ[𝓝 z]
        fun w => inversion (vertex w : OnePoint ℂ) := by
      filter_upwards [A_continuous.continuousAt.eventually
        (isOpen_compl_singleton.mem_nhds hA)] with w hw
      exact sphereInvariant_eq_reciprocal_vertex hw
    exact (continuousAt_congr he).mpr
      (inversion.continuous.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp hc))
  · have hc : ContinuousAt face z :=
      (A_continuous.continuousAt.pow 3).div D_continuous.continuousAt hD
    have he : (fun w : ℂ => sphereInvariant (w : OnePoint ℂ)) =ᶠ[𝓝 z]
        fun w => (face w : OnePoint ℂ) := by
      filter_upwards [D_continuous.continuousAt.eventually
        (isOpen_compl_singleton.mem_nhds hD)] with w hw
      exact sphereInvariant_at_finite hw
    exact (continuousAt_congr he).mpr (OnePoint.continuous_coe.continuousAt.comp hc)

theorem sphereInvariant_continuous : Continuous sphereInvariant := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | infty =>
    have hAt : ContinuousAt sphereInvariant (inversion OnePoint.infty) := by
      rw [inversion_infty]
      exact sphereInvariant_continuousAt_coe 0
    have h : ContinuousAt (sphereInvariant ∘ inversion) OnePoint.infty :=
      hAt.comp inversion.continuous.continuousAt
    have he : sphereInvariant ∘ inversion = sphereInvariant :=
      funext sphereInvariant_inversion
    rwa [he] at h
  | coe z => exact sphereInvariant_continuousAt_coe z

/-- The global invariant of the actual curve, through its branch projection. -/
def curveInvariant : Space → OnePoint ℂ := sphereInvariant ∘ branch

theorem curveInvariant_continuous : Continuous curveInvariant :=
  sphereInvariant_continuous.comp BranchProjection.branch_continuous

theorem curveInvariant_hyperelliptic (p : Space) :
    curveInvariant (GlobalReciprocal.hyperelliptic p) = curveInvariant p := by
  unfold curveInvariant
  rw [Function.comp_apply, Function.comp_apply, BranchProjection.branch_even]

theorem curveInvariant_finite (p : Affine) :
    curveInvariant (inclusion false p) = sphereInvariant (p.val.1 : OnePoint ℂ) := by
  rw [curveInvariant, Function.comp_apply, BranchProjection.branch_first] <;> rfl

@[simp] theorem curveInvariant_infty : curveInvariant infinity = OnePoint.infty := by
  rw [curveInvariant, Function.comp_apply, BranchProjection.branch_infinity, sphereInvariant_infty]

end Bolza.SpectralTrace.BolzaTriangleGeometryInvariant

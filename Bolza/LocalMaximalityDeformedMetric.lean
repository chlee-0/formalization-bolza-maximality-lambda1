/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceAtlasVolume

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityDeformedMetric
open Topology Set Bornology Bundle
open scoped InnerProductSpace
variable {X : Type*} {E : X → Type*}
  [∀ p, TopologicalSpace (E p)] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, IsTopologicalAddGroup (E p)] [∀ p, ContinuousConstSMul ℝ (E p)]
  [g0 : RiemannianBundle E]
variable (L : ∀ p, E p ≃L[ℝ] E p) (q : X → ℝ)

/-- Pull back the actual baseline fiber inner product, with its positive scalar factor. -/
def form (p : X) : E p →L[ℝ] E p →L[ℝ] ℝ :=
  q p • (innerSL ℝ).bilinearComp (L p).toContinuousLinearMap (L p).toContinuousLinearMap

theorem form_apply (p : X) (v w : E p) :
    form L q p v w = q p * inner ℝ (L p v) (L p w) := rfl

theorem form_symm (p : X) (v w : E p) : form L q p v w = form L q p w v := by
  rw [form_apply,form_apply,real_inner_comm]

theorem form_pos (hq : ∀ p, 0 < q p) (p : X) (v : E p) (hv : v ≠ 0) :
    0 < form L q p v v := by
  rw [form_apply]
  exact mul_pos (hq p) (real_inner_self_pos.mpr ((L p).map_ne_zero_iff.mpr hv))

/-- The pulled-back unit ball is bounded in the original tangent topology. -/
theorem unit_bounded (hq : ∀ p, 0 < q p) (p : X) :
    IsVonNBounded ℝ {v : E p | form L q p v v < 1} := by
  apply (NormedSpace.isVonNBounded_iff ℝ).mpr
  have hb := (L p).symm.toContinuousLinearMap.lipschitzWith.isBounded_image
    (Metric.isBounded_closedBall (x := (0 : E p)) (r := 1 + (q p)⁻¹))
  apply hb.subset
  intro v hv
  have hv' : q p * ‖L p v‖ ^ 2 < 1 := by
    simpa only [Set.mem_setOf_eq,form_apply,real_inner_self_eq_norm_sq] using hv
  have hn : ‖L p v‖ ^ 2 < (q p)⁻¹ := by
    have hh := (lt_div_iff₀ (hq p)).mpr (show ‖L p v‖^2 * q p < 1 by nlinarith [hv'])
    simpa only [one_div] using hh
  have hnorm : ‖L p v‖ ≤ 1 + (q p)⁻¹ := by
    nlinarith [sq_nonneg (‖L p v‖ - 1/2)]
  refine ⟨L p v, ?_, (L p).symm_apply_apply v⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using hnorm

/-- A constructed topology-compatible metric, with no supplied metric-correctness premise. -/
def metric (hq : ∀ p, 0 < q p) : RiemannianMetric E where
  inner := form L q
  symm := form_symm L q
  pos := form_pos L q hq
  isVonNBounded := unit_bounded L q hq
  continuousAt p := by
    simp_rw [form_apply]
    fun_prop

/-- Install the constructed inner products on the same actual fibers. -/
def bundle (hq : ∀ p, 0 < q p) : RiemannianBundle E := ⟨metric L q hq⟩

theorem installed_inner (hq : ∀ p, 0 < q p) (p : X) (v w : E p) :
    letI := bundle L q hq
    inner ℝ v w = form (g0 := g0) L q p v w := rfl

/-- For a selfadjoint chart distortion, this vector is the new metric gradient. -/
def gradient (p : X) (x : E p) : E p :=
  (q p)⁻¹ • (L p).symm ((L p).symm x)

theorem gradient_pair (hq : ∀ p, 0 < q p)
    (hL : ∀ p (v w : E p), inner ℝ (L p v) w = inner ℝ v (L p w))
    (p : X) (x v : E p) : form L q p (gradient L q p x) v = inner ℝ x v := by
  rw [form_apply,gradient,map_smul,ContinuousLinearEquiv.apply_symm_apply,real_inner_smul_left]
  rw [← hL p ((L p).symm x) v,ContinuousLinearEquiv.apply_symm_apply]
  rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (hq p)),one_mul]

/-- The vector satisfies the actual differential pairing once the baseline gradient does. -/
theorem gradient_differential (hq : ∀ p, 0 < q p)
    (hL : ∀ p (v w : E p), inner ℝ (L p v) w = inner ℝ v (L p w))
    (p : X) (df : E p →ₗ[ℝ] ℝ) (x : E p)
    (hx : ∀ v, inner ℝ x v = df v) :
    ∀ v, form L q p (gradient L q p x) v = df v := by
  intro v
  rw [gradient_pair L q hq hL,hx]

/-- A metric gradient representing that same differential is unique. -/
theorem gradient_unique (hq : ∀ p, 0 < q p)
    (hL : ∀ p (v w : E p), inner ℝ (L p v) w = inner ℝ v (L p w))
    (p : X) (df : E p →ₗ[ℝ] ℝ) (x : E p) (hx : ∀ v, inner ℝ x v = df v)
    (y : E p) (hy : ∀ v, form L q p y v = df v) : y = gradient L q p x := by
  by_contra hn
  have hz : form L q p (y - gradient L q p x) (y - gradient L q p x) = 0 := by
    rw [(form L q p).map_sub y (gradient L q p x)]
    change form L q p y (y - gradient L q p x) -
      form L q p (gradient L q p x) (y - gradient L q p x) = 0
    rw [hy, gradient_differential L q hq hL p df x hx]
    ring
  exact (ne_of_gt (form_pos L q hq p _ (sub_ne_zero.mpr hn))) hz

/-- The exact metric energy before applying a geometric volume factor. -/
theorem gradient_energy (hq : ∀ p, 0 < q p) (p : X) (x y : E p) :
    form L q p (gradient L q p x) (gradient L q p y) =
      (q p)⁻¹ * inner ℝ ((L p).symm x) ((L p).symm y) := by
  rw [form_apply,gradient,gradient,map_smul,map_smul,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    real_inner_smul_left,real_inner_smul_right]
  field_simp [ne_of_gt (hq p)]

end Bolza.LocalMaximalityDeformedMetric

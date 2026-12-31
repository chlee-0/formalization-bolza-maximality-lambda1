/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityDeformedMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityMetricPullback
open Topology Set Bornology Bundle
open scoped InnerProductSpace
variable {X : Type*} {E F : X → Type*}
  [∀ p, TopologicalSpace (E p)] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, IsTopologicalAddGroup (E p)] [∀ p, ContinuousConstSMul ℝ (E p)]
  [∀ p, TopologicalSpace (F p)] [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [∀ p, IsTopologicalAddGroup (F p)] [∀ p, ContinuousConstSMul ℝ (F p)]
  [gC : RiemannianBundle F]
variable (T : ∀ p, E p ≃L[ℝ] F p)

def form (p : X) : E p →L[ℝ] E p →L[ℝ] ℝ :=
  by
    letI : IsNormableSpace ℝ (E p) := (T p).isNormableSpace
    exact (innerSL ℝ).bilinearComp (T p).toContinuousLinearMap (T p).toContinuousLinearMap

theorem form_apply (p : X) (v w : E p) : form T p v w = gC.g.inner p (T p v) (T p w) := rfl

theorem unit_set (p : X) : {v : E p | form T p v v < 1} =
    (T p).symm '' {v : F p | gC.g.inner p v v < 1} := by
  ext v
  constructor
  · intro h
    exact ⟨T p v,h,(T p).symm_apply_apply v⟩
  · rintro ⟨w,hw,rfl⟩
    simpa only [Set.mem_setOf_eq,form_apply,ContinuousLinearEquiv.apply_symm_apply] using hw

theorem unit_bounded (p : X) : IsVonNBounded ℝ {v : E p | form T p v v < 1} := by
  rw [unit_set]
  exact (gC.g.isVonNBounded p).image (T p).symm.toContinuousLinearMap

def metric : RiemannianMetric E where
  inner := form T
  symm p v w := by simpa only [form_apply] using gC.g.symm p (T p v) (T p w)
  pos p v hv := gC.g.pos p (T p v) ((T p).map_ne_zero_iff.mpr hv)
  continuousAt p := by simp_rw [form_apply]; fun_prop
  isVonNBounded := unit_bounded T

@[instance_reducible]
def bundle : RiemannianBundle E := ⟨metric T⟩

theorem installed_inner (p : X) (v w : E p) :
    letI := bundle T
    inner ℝ v w = gC.g.inner p (T p v) (T p w) := rfl

def gradient (p : X) (x : F p) : E p := (T p).symm x

theorem gradient_pair (p : X) (x : F p) (v : E p) :
    form T p (gradient T p x) v = gC.g.inner p x (T p v) := by
  simp only [form_apply,gradient,ContinuousLinearEquiv.apply_symm_apply]

theorem gradient_differential (p : X) (df : F p →ₗ[ℝ] ℝ) (x : F p)
    (hx : ∀ v, gC.g.inner p x v = df v) (v : E p) :
    form T p (gradient T p x) v = df (T p v) := by rw [gradient_pair,hx]

theorem gradient_energy (p : X) (x y : F p) :
    form T p (gradient T p x) (gradient T p y) = gC.g.inner p x y := by
  simp only [form_apply,gradient,ContinuousLinearEquiv.apply_symm_apply]
theorem gradient_unique (p : X) (df : F p →ₗ[ℝ] ℝ) (x : F p)
    (hx : ∀ v, gC.g.inner p x v = df v) (y : E p)
    (hy : ∀ v, form T p y v = df (T p v)) : y = gradient T p x := by
  have h : form T p (y-gradient T p x) (y-gradient T p x) = 0 := by
    rw [(form T p).map_sub]
    change form T p y (y - gradient T p x) -
      form T p (gradient T p x) (y - gradient T p x) = 0
    rw [hy, gradient_differential T p df x hx]
    ring
  by_contra hn
  exact (ne_of_gt ((metric T).pos p _ (sub_ne_zero.mpr hn))) h
end Bolza.LocalMaximalityMetricPullback


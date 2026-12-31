/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityGaugeConnection
public import Bolza.LocalMaximalityDeformedMetric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 2000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityMetricRescale
open Topology Bundle
open scoped Manifold ContDiff
open ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)
local instance : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
local instance : ∀ p : M, TopologicalSpace (TangentSpace P p →L[ℝ] ℝ) := fun p => inferInstance
local instance : ∀ p : M, AddCommGroup (TangentSpace P p →L[ℝ] ℝ) := fun p => ContinuousLinearMap.addCommGroup
local instance : ∀ p : M, Module ℝ (TangentSpace P p →L[ℝ] ℝ) := fun p => ContinuousLinearMap.module
local instance : ∀ p : M, TopologicalSpace (TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ) := fun p => inferInstance
set_option synthInstance.maxHeartbeats 20000 in
local instance : TopologicalSpace (TotalSpace (Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (fun p : M => TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ)) := inferInstance
variable [g : RiemannianBundle (fun p : M => TangentSpace P p)]
/-- Derive regularity of the literal metric by rescaling a regular actual metric tensor. -/
theorem smooth_of_conformal (h : RiemannianBundle (fun p : M => TangentSpace P p))
    (f : M → ℝ) (hf : ContMDiff P 𝓘(ℝ,ℝ) ∞ f)
    (hh : letI := h; IsContMDiffRiemannianBundle P ∞ Plane (fun p : M => TangentSpace P p))
    (hp : ∀ p v w,h.g.inner p v w=Real.exp (2*f p)*g.g.inner p v w) :
    letI := g
    IsContMDiffRiemannianBundle P ∞ Plane (fun p : M => TangentSpace P p) := by
  letI := g
  obtain ⟨G,hG,hGi'⟩ : ∃ G : (p : M) → TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ,
      ContMDiff P ((P).prod 𝓘(ℝ,Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,G p⟩ : TotalSpace (Plane →L[ℝ] Plane →L[ℝ] ℝ) _)) ∧
      ∀ p v w,h.g.inner p v w=G p v w := by
    letI := h
    exact hh.exists_contMDiff
  have hs : ContMDiff P 𝓘(ℝ,ℝ) ∞ (fun p => Real.exp (-(2*f p))) := by
    exact Real.contDiff_exp.contMDiff.comp ((contMDiff_const.mul hf).neg)
  letI : ∀ p : M, AddCommGroup (TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ) :=
    fun p => ContinuousLinearMap.addCommGroup
  letI : ∀ p : M, Module ℝ (TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ) :=
    fun p => ContinuousLinearMap.module
  have hscaled := hs.smul_section (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (V := fun p : M => TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] ℝ) hG
  refine ⟨(fun p => Real.exp (-(2*f p)) • G p),hscaled,?_⟩
  intro p v w
  change g.g.inner p v w=Real.exp (-(2*f p))*G p v w
  rw [←hGi',hp,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
end Bolza.LocalMaximalityMetricRescale
run_cmd do
  let n := ``Bolza.LocalMaximalityMetricRescale.smooth_of_conformal
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

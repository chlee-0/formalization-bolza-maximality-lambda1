/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelGram
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartFields
open Topology Set Bundle
open scoped Manifold ContDiff
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
/-- The actual mixed-model chart differential as a continuous linear equivalence. -/
def chartEquiv (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    TangentSpace P p ≃L[ℝ] ℂ := by
  letI := ThinPartRealModel.chartedSpace M
  exact (LocalMaximalityModelMetric.tangentEquiv p).trans
    ((mdifferentiable_of_mem_atlas (I := C) hc).mfderiv hp)
/-- A total field. All geometric claims below are restricted to the genuine chart source. -/
def field (c : OpenPartialHomeomorph M ℂ) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    (p : M) → TangentSpace P p := by
  letI := ThinPartRealModel.chartedSpace M
  exact VectorField.mpullback P C c (fun _ : ℂ => v)

theorem chart_regular (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    ContMDiffAt P C ω c p := by
  letI := ThinPartRealModel.chartedSpace M
  exact (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := C) (n := ω) hc) hp).comp p
    ThinPartRealModel.identity_to_complex.contMDiffAt

theorem chartEquiv_coe (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    (chartEquiv c hc p hp).toContinuousLinearMap = mfderiv P C c p := by
  letI := ThinPartRealModel.chartedSpace M
  change (mfderiv C C c p).comp (LocalMaximalityModelMetric.tangentEquiv p).toContinuousLinearMap = _
  rw [LocalMaximalityModelMetric.tangentEquiv_coe]
  symm
  exact mfderiv_comp p
    ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := C) (n := ω) hc) hp).mdifferentiableAt (by simp))
    (ThinPartRealModel.identity_to_complex.mdifferentiableAt (by simp))

theorem field_eq (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (v : ℂ) (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    field c v p = (chartEquiv c hc p hp).symm v := by
  letI := ThinPartRealModel.chartedSpace M
  change (mfderiv P C c p).inverse v = _
  rw [← chartEquiv_coe c hc p hp,ContinuousLinearMap.inverse_equiv]
  rfl

theorem field_model (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (v : ℂ) (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    LocalMaximalityModelMetric.tangentEquiv p (field c v p) =
      ((mdifferentiable_of_mem_atlas (I := C) hc).mfderiv hp).symm v := by
  letI := ThinPartRealModel.chartedSpace M
  rw [field_eq c hc v p hp]
  change LocalMaximalityModelMetric.tangentEquiv p
    ((LocalMaximalityModelMetric.tangentEquiv p).symm _) = _
  exact (LocalMaximalityModelMetric.tangentEquiv p).apply_symm_apply _

theorem field_inverse_chart (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (z : ℂ) (hz : z ∈ c.target) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    field c v (c.symm z)=mfderiv C P c.symm z v := by
  letI := ThinPartRealModel.chartedSpace M
  apply (LocalMaximalityModelMetric.tangentEquiv (c.symm z)).injective
  rw [field_model c hc v (c.symm z) (c.map_target hz)]
  change ((mdifferentiable_of_mem_atlas (I := C) hc).mfderiv (c.map_target hz)).symm v = _
  rw [LocalMaximalityModelGram.derivative c.symm z
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := C) (n := ω) hc) hz)]
  change mfderiv C C c.symm (c (c.symm z)) v=mfderiv C C c.symm z v
  rw [c.right_inv hz]

theorem field_forward (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (v : ℂ) (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    mfderiv P C c p (field c v p) = v := by
  letI := ThinPartRealModel.chartedSpace M
  rw [field_eq c hc v p hp,← chartEquiv_coe c hc p hp]
  exact (chartEquiv c hc p hp).apply_symm_apply v

theorem field_left (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    ∀ w : TangentSpace P p,field c (mfderiv P C c p w) p = w := by
  letI := ThinPartRealModel.chartedSpace M
  intro w
  rw [field_eq c hc _ p hp,← chartEquiv_coe c hc p hp]
  exact (chartEquiv c hc p hp).symm_apply_apply w

theorem field_span (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    ∀ w : TangentSpace P p,w = (mfderiv P C c p w).re • field c 1 p +
      (mfderiv P C c p w).im • field c Complex.I p := by
  letI := ThinPartRealModel.chartedSpace M
  intro w
  apply (chartEquiv c hc p hp).injective
  rw [map_add,map_smul,map_smul]
  have h (v : ℂ) : chartEquiv c hc p hp (field c v p)=v := by
    rw [field_eq c hc v p hp]
    exact (chartEquiv c hc p hp).apply_symm_apply v
  rw [h,h]
  rw [← chartEquiv_coe c hc p hp]
  apply Complex.ext <;> simp <;> rfl

theorem constant_regular (v : ℂ) :
    ContMDiff C (C).tangent ∞ (fun z : ℂ => (⟨z,v⟩ : TangentBundle C ℂ)) := by
  intro z
  rw [contMDiffAt_section_iff]
  simpa only [trivializationAt_model_space_apply] using
    (contMDiff_const : ContMDiff C C ∞ (fun _ : ℂ => v)) z

theorem field_regular (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (v : ℂ) (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ContMDiffAt P (P).tangent ∞ (fun q => (⟨q,field c v q⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hi : (mfderiv P C c p).IsInvertible := by
    rw [← chartEquiv_coe c hc p hp]
    exact ContinuousLinearMap.isInvertible_equiv
  exact (constant_regular v (c p)).mpullback_vectorField_preimage (chart_regular c hc p hp) hi (by simp)

theorem constant_bracket (v w : ℂ) :
    VectorField.mlieBracket C (fun _ : ℂ => v) (fun _ : ℂ => w) = 0 := by
  rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
  funext z
  simp [VectorField.lieBracketWithin]

theorem field_bracket (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (v w : ℂ) (p : M) (hp : p ∈ c.source) :
    letI := ThinPartRealModel.chartedSpace M
    VectorField.mlieBracket P (field c v) (field c w) p = 0 := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have h := VectorField.mpullback_mlieBracket ((constant_regular v).mdifferentiableAt (by simp))
    ((constant_regular w).mdifferentiableAt (by simp))
    (chart_regular c hc p hp) (by simp)
  rw [constant_bracket,VectorField.mpullback_zero] at h
  exact h.symm
theorem scalar_derivative (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (f : ℂ → ℝ) (p : M) (hp : p ∈ c.source) (hf : DifferentiableAt ℝ f (c p))
    (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    mvfderiv P (f ∘ c) p (field c v p) = fderiv ℝ f (c p) v := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  rw [mvfderiv_comp_apply p hf.mdifferentiableAt
    ((chart_regular c hc p hp).mdifferentiableAt (by simp)),field_forward c hc v p hp]
  rw [mvfderiv_eq_fderiv]
  rfl

end Bolza.LocalMaximalityChartFields
run_cmd do
  for n in [``Bolza.LocalMaximalityChartFields.chartEquiv, ``Bolza.LocalMaximalityChartFields.field,
      ``Bolza.LocalMaximalityChartFields.chart_regular, ``Bolza.LocalMaximalityChartFields.chartEquiv_coe,
      ``Bolza.LocalMaximalityChartFields.field_eq, ``Bolza.LocalMaximalityChartFields.field_inverse_chart, ``Bolza.LocalMaximalityChartFields.field_model, ``Bolza.LocalMaximalityChartFields.field_forward,
      ``Bolza.LocalMaximalityChartFields.field_left, ``Bolza.LocalMaximalityChartFields.field_span, ``Bolza.LocalMaximalityChartFields.constant_regular, ``Bolza.LocalMaximalityChartFields.field_regular,
      ``Bolza.LocalMaximalityChartFields.constant_bracket, ``Bolza.LocalMaximalityChartFields.field_bracket, ``Bolza.LocalMaximalityChartFields.scalar_derivative] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

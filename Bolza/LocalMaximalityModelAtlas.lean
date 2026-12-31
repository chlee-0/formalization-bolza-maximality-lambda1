/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityModelAtlas
open Topology Set Bundle
open scoped ContDiff Manifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]

def complexChart (c : OpenPartialHomeomorph M ThinPartFermi.Plane) : OpenPartialHomeomorph M ℂ :=
  c.trans ThinPartRealModel.coordinates.symm.toHomeomorph.toOpenPartialHomeomorph

theorem chart_maximal (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ IsManifold.maximalAtlas C ω M) :
    letI := ThinPartRealModel.chartedSpace M
    ThinPartRealModel.chart c ∈ IsManifold.maximalAtlas P ω M := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro p hp
    have H := (ThinPartRealModel.coordinates.contDiff.contMDiff.contMDiffAt).comp p
      ((contMDiffAt_of_mem_maximalAtlas hc (by simpa [ThinPartRealModel.chart_source] using hp)).comp p
        (ThinPartRealModel.identity_to_complex.contMDiffAt))
    exact H.contMDiffWithinAt
  · intro z hz
    have H := (ThinPartRealModel.identity_to_real.contMDiffAt).comp z
      ((contMDiffAt_symm_of_mem_maximalAtlas hc (by
        have h := hz
        rw [ThinPartRealModel.chart_target] at h
        obtain ⟨u,hu,he⟩ := h
        rw [← he,ContinuousLinearEquiv.symm_apply_apply]
        exact hu)).comp z
        (ThinPartRealModel.coordinates.symm.contDiff.contMDiff.contMDiffAt))
    exact H.contMDiffWithinAt

theorem complexChart_maximal (c : OpenPartialHomeomorph M ThinPartFermi.Plane) :
    letI := ThinPartRealModel.chartedSpace M
    c ∈ IsManifold.maximalAtlas P ω M → complexChart c ∈ IsManifold.maximalAtlas C ω M := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  intro hc
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro p hp
    have hp' : p ∈ c.source := by simpa [complexChart] using hp
    have H := (ThinPartRealModel.coordinates.symm.contDiff.contMDiff.contMDiffAt).comp p
      ((contMDiffAt_of_mem_maximalAtlas hc hp').comp p ThinPartRealModel.identity_to_real.contMDiffAt)
    exact H.contMDiffWithinAt
  · intro z hz
    have hz' : ThinPartRealModel.coordinates z ∈ c.target := by simpa [complexChart] using hz
    have H := ThinPartRealModel.identity_to_complex.contMDiffAt.comp z
      ((contMDiffAt_symm_of_mem_maximalAtlas hc hz').comp z
        ThinPartRealModel.coordinates.contDiff.contMDiff.contMDiffAt)
    exact H.contMDiffWithinAt
theorem chart_complexChart (c : OpenPartialHomeomorph M ThinPartFermi.Plane) :
    ThinPartRealModel.chart (complexChart c) = c := by
  ext p <;> simp [ThinPartRealModel.chart,complexChart]

theorem complexChart_chart (c : OpenPartialHomeomorph M ℂ) :
    complexChart (ThinPartRealModel.chart c) = c := by
  ext p <;> simp [ThinPartRealModel.chart,complexChart]
theorem parameter_derivative (F : ℂ → M) (z : ℂ) (hf : MDifferentiableAt C C F z) :
    letI := ThinPartRealModel.chartedSpace M
    (LocalMaximalityModelMetric.tangentEquiv (F z)).toContinuousLinearMap.comp
      (mfderiv P P (F ∘ ThinPartRealModel.coordinates.symm) (ThinPartRealModel.coordinates z)) =
      (mfderiv C C F z).comp ThinPartRealModel.coordinates.symm.toContinuousLinearMap := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hcoords : MDifferentiableAt P C ThinPartRealModel.coordinates.symm
      (ThinPartRealModel.coordinates z) := ThinPartRealModel.coordinates.symm.differentiableAt.mdifferentiableAt
  have hf' : MDifferentiableAt C C F (ThinPartRealModel.coordinates.symm (ThinPartRealModel.coordinates z)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
  have hF := (ThinPartRealModel.identity_to_real.mdifferentiableAt (by simp)).comp
    (ThinPartRealModel.coordinates z) (hf'.comp (ThinPartRealModel.coordinates z) hcoords)
  have H := mfderiv_comp (ThinPartRealModel.coordinates z)
    (ThinPartRealModel.identity_to_complex.mdifferentiableAt (by simp)) hF
  have K := mfderiv_comp (ThinPartRealModel.coordinates z) hf' hcoords
  have hcoord : mfderiv P C ThinPartRealModel.coordinates.symm
      (ThinPartRealModel.coordinates z) = ThinPartRealModel.coordinates.symm.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv,ThinPartRealModel.coordinates.symm.hasFDerivAt.fderiv]
    rfl
  rw [hcoord] at K
  rw [LocalMaximalityModelMetric.tangentEquiv_coe]
  simp only [Function.comp_def] at H K
  rw [ThinPartRealModel.coordinates.symm_apply_apply] at H K
  exact H.symm.trans K
variable [gC : Bundle.RiemannianBundle (fun p : M => TangentSpace C p)]

theorem parameter_inner (F : ℂ → M) (z : ℂ) (hf : MDifferentiableAt C C F z)
    (a b : ThinPartFermi.Plane) :
    letI := ThinPartRealModel.chartedSpace M
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    inner ℝ (mfderiv P P (F ∘ ThinPartRealModel.coordinates.symm) (ThinPartRealModel.coordinates z) a)
      (mfderiv P P (F ∘ ThinPartRealModel.coordinates.symm) (ThinPartRealModel.coordinates z) b) =
      gC.g.inner (F z) (mfderiv C C F z (ThinPartRealModel.coordinates.symm a))
        (mfderiv C C F z (ThinPartRealModel.coordinates.symm b)) := by
  letI := ThinPartRealModel.chartedSpace M
  have H := parameter_derivative F z hf
  have Ha := congrArg (fun L => L a) H
  have Hb := congrArg (fun L => L b) H
  rw [LocalMaximalityModelMetric.inner_eq (gC := gC)]
  simp only [Function.comp_apply,ThinPartRealModel.coordinates.symm_apply_apply]
  exact congrArg₂ (fun u v : TangentSpace C (F z) => gC.g.inner (F z) u v) Ha Hb

theorem coordinate_basis (j : Fin 2) :
    ThinPartRealModel.coordinates.symm (ThinPartFermiMetricVolume.coordinateVector j) =
      Complex.orthonormalBasisOneI j := by
  fin_cases j <;> simp [ThinPartRealModel.coordinates,ThinPartFermiMetricVolume.coordinateVector,Complex.equivRealProdCLM_symm_apply]
end Bolza.LocalMaximalityModelAtlas

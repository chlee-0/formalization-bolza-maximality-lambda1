/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2FMetricTransport.Base

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.R2FMetricTransport.Metric

open Set Topology Bornology Bundle GluedCurve R2FMetricTransport.Base
open scoped ContDiff Manifold UpperHalfPlane

local notation "R" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local instance orbitCharts : ChartedSpace ThinPartFermi.Plane Orbit :=
  ThinPartAmbientCharts.chartedSpace group disjoint

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Q : OctagonQuotient X} (F : BiholomorphicComparison Q)

def inverseTangent (p : Space) :
    letI := ThinPartAmbientCharts.chartedSpace group disjoint
    TangentSpace R p ≃L[ℝ] TangentSpace P ((quotient F).symm p) :=
  ((realComparison F).symm.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)

def orbitMetric :
    letI := ThinPartAmbientCharts.chartedSpace group disjoint
    RiemannianMetric (fun q : Orbit => TangentSpace P q) :=
  ThinPartAmbientMetric.riemannianMetric group disjoint analytic

def transportedForm (p : Space) : TangentSpace R p →L[ℝ] TangentSpace R p →L[ℝ] ℝ :=
  let L := (inverseTangent F p).toContinuousLinearMap
  (orbitMetric.inner ((quotient F).symm p)).bilinearComp L L

theorem transportedForm_unit_bounded (p : Space) :
    IsVonNBounded ℝ {v : TangentSpace R p | transportedForm F p v v < 1} := by
  let L := inverseTangent F p
  have h : {v : TangentSpace R p | transportedForm F p v v < 1} =
      L.symm '' {w | orbitMetric.inner ((quotient F).symm p) w w < 1} := by
    ext v
    constructor
    · intro hv
      exact ⟨L v, hv, L.symm_apply_apply v⟩
    · rintro ⟨w, hw, rfl⟩
      change orbitMetric.inner ((quotient F).symm p) (L (L.symm w)) (L (L.symm w)) < 1
      rw [L.apply_symm_apply]
      exact hw
  rw [h]
  exact (orbitMetric.isVonNBounded ((quotient F).symm p)).image L.symm.toContinuousLinearMap

/-- Transport of the established ambient quotient metric along the inverse of
the comparison, on the original real tangent bundle of the curve. -/
def transportedMetric (F : BiholomorphicComparison Q) :
    RiemannianBundle (fun p : Space => TangentSpace R p) :=
  ⟨{ inner := transportedForm F
     symm := fun p v w => orbitMetric.symm ((quotient F).symm p)
       (inverseTangent F p v) (inverseTangent F p w)
     pos := fun p v hv => orbitMetric.pos ((quotient F).symm p)
       (inverseTangent F p v) ((inverseTangent F p).map_ne_zero_iff.mpr hv)
     continuousAt := by
       intro p
       let L := inverseTangent F p
       change ContinuousAt (fun v : TangentSpace R p =>
         orbitMetric.inner ((quotient F).symm p) (L v) (L v)) 0
       exact (orbitMetric.continuousAt ((quotient F).symm p)).comp_of_eq
         L.continuous.continuousAt L.map_zero
     isVonNBounded := transportedForm_unit_bounded F }⟩

theorem transported_inner (p : Space) (v w : TangentSpace R p) :
    (transportedMetric F).g.inner p v w =
      orbitMetric.inner ((quotient F).symm p) (inverseTangent F p v) (inverseTangent F p w) :=
  rfl

private theorem inverseTangent_projection (z : ℍ) (v : TangentSpace R z) :
    inverseTangent F (projection F z) (mfderiv R R (projection F) z v) =
      mfderiv R P (ThinPartEmbeddedCollar.ambientProjection group) z v := by
  let e := (realComparison F).symm
  have h : (e : Space → Orbit) ∘ projection F = ThinPartEmbeddedCollar.ambientProjection group := by
    funext u
    exact (quotient F).symm_apply_apply _
  have hd := mfderiv_comp_apply z (e.contMDiff.mdifferentiable (by simp) _)
    ((projection_real F z).mdifferentiableAt (by simp)) v
  rw [h] at hd
  exact hd.symm

theorem transported_pullback (z : ℍ) (v w : TangentSpace R z) :
    (transportedMetric F).g.inner (projection F z)
      (mfderiv R R (projection F) z v) (mfderiv R R (projection F) z w) =
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w) := by
  rw [transported_inner, inverseTangent_projection F z v, inverseTangent_projection F z w]
  change ThinPartAmbientMetric.metricMap group disjoint analytic
    ((quotient F).symm (quotient F (ThinPartEmbeddedCollar.ambientProjection group z))) _ _ = _
  rw [(quotient F).symm_apply_apply]
  exact ThinPartAmbientMetric.metric_projection group disjoint analytic z v w

end Bolza.R2FMetricTransport.Metric

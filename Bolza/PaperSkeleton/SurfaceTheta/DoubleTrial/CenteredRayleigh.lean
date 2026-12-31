/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Quotient
import Bolza.ThinPartAmbientCentering

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.CenteredRayleigh

open Bundle MeasureTheory Set
open scoped Bundle Manifold
open PaperSkeleton.Model (Surface regularMetric lambda1)
open LipschitzNativeH1.Admission (SourceH1 sourceVolume sourceValue sourceDirichlet)
open Integrals.Quotient (centeredMass trialQuotient)
open ThinPartFermi (Plane)
open ThinPartEmbeddedCollar (Ambient)
open ThinPartAmbientCharts (chartedSpace analytic_manifold)

variable (X : Surface)
local notation "Γ" => X.group
local notation "hd" => X.disjoint
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "A" => ThinPartAmbientL2.canonicalCover Γ hd
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ hd
local notation "E" => ThinPartSourceH1.h1Equiv Γ hd X.projection X.quotient
  X.projection_eq X.localDiffeo X.pullback A

private theorem centered_mass_pull [IsFiniteMeasure ν] (u : SourceH1 X) :
    ‖ThinPartAmbientScalarH1.value A ha (ThinPartAmbientCentering.center A ha (E u))‖ ^ 2 =
      centeredMass (sourceVolume X) (sourceValue X u) := by
  have hmean : ThinPartAmbientCentering.mean A ha (E u) =
      (∫ y, sourceValue X u y ∂sourceVolume X) / (sourceVolume X).real univ := by
    have hvol : ThinPartAmbientCentering.area (h := hd) = (sourceVolume X).real univ :=
      congrArg ENNReal.toReal (ThinPartSourceVolume.total_volume Γ hd X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback).symm
    rw [ThinPartAmbientCentering.mean,
      ThinPartSourceOperator.value_pull Γ hd X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback A u,
      ThinPartSourceThin.integral_pull Γ hd X.projection X.quotient
        X.projection_eq X.localDiffeo X.pullback, hvol]
  let m := (∫ y, sourceValue X u y ∂sourceVolume X) / (sourceVolume X).real univ
  let F : X.carrier → ℝ := fun y => (sourceValue X u y - m) ^ 2
  have hF : AEStronglyMeasurable F (sourceVolume X) :=
    ((Lp.memLp (sourceValue X u)).aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2
  rw [ThinPartAmbientL2.scalar_norm_sq Γ hd]
  change _ = ∫ y, F y ∂sourceVolume X
  rw [← ThinPartSourceVolume.forward_integral Γ hd X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback F hF]
  apply integral_congr_ae
  have hv := ThinPartAmbientCentering.center_value_ae A ha (E u)
  rw [hmean, ThinPartSourceOperator.value_pull Γ hd X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A u] at hv
  filter_upwards [hv, ThinPartSourceVolume.scalarPull_ae Γ hd X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (sourceValue X u)] with q hq hp
  change ThinPartSourceVolume.scalarL2Equiv Γ hd X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (sourceValue X u) q = _ at hp
  change _ = (sourceValue X u (X.quotient q) - m) ^ 2
  rw [hq, hp]

private theorem centered_energy_pull [IsFiniteMeasure ν] (u : SourceH1 X) :
    ThinPartAmbientResolvent.dirichlet A ha (ThinPartAmbientCentering.center A ha (E u))
        (ThinPartAmbientCentering.center A ha (E u)) = sourceDirichlet X u u := by
  letI := chartedSpace Γ hd
  letI := analytic_manifold Γ hd ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace 𝓘(ℝ, Plane) q) :=
    ThinPartAmbientMetric.bundle Γ hd ha
  unfold sourceDirichlet
  rw [ThinPartSourceOperator.dirichlet_pull Γ hd X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback A u u,
    ThinPartAmbientResolvent.dirichlet_self, ThinPartAmbientResolvent.dirichlet_self,
    ThinPartAmbientCentering.center_energy]

/-- Subtract the volume mean in the full H¹ domain and apply the intrinsic
first-value characterization to the centered trial. -/
theorem lambda1_le_trialQuotient (u : SourceH1 X)
    (hpos : 0 < centeredMass (sourceVolume X) (sourceValue X u)) :
    lambda1 X ≤ trialQuotient X u := by
  letI := regularMetric X
  letI : CompactSpace (Ambient Γ) := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ hd ha
  let w := ThinPartAmbientCentering.center A ha (E u)
  have hw := (ThinPartAmbientFirstEigenvalue.meanZero_iff
    (ThinPartAmbientScalarH1.value A ha w)).mpr (ThinPartAmbientCentering.center_mean_zero A ha (E u))
  have hb := ThinPartAmbientEigenspaces.firstValue_bound A ha w hw
  have hfirst : lambda1 X = ThinPartAmbientEigenspaces.firstValue A ha :=
    ThinPartIntrinsicSpectrum.lambda1_eq_firstValue Γ hd X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A
  change ThinPartAmbientEigenspaces.firstValue A ha *
      ‖ThinPartAmbientScalarH1.value A ha (ThinPartAmbientCentering.center A ha (E u))‖ ^ 2 ≤
    ThinPartAmbientResolvent.dirichlet A ha (ThinPartAmbientCentering.center A ha (E u))
      (ThinPartAmbientCentering.center A ha (E u)) at hb
  rw [← hfirst, centered_mass_pull X u, centered_energy_pull X u] at hb
  exact (le_div_iff₀ hpos).2 hb

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.CenteredRayleigh

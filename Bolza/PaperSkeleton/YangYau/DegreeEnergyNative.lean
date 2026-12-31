/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyBase
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Bolza.LipschitzNativeH1.Admission
import Bolza.ThinPartSourceSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyNative

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace
open Model ThinPartFermi ThinPartEmbeddedCollar DegreeEnergyBase
open LipschitzNativeH1.Admission

local notation "P" => 𝓘(ℝ, Plane)

private abbrev cover (X : Surface) := ThinPartAmbientL2.canonicalCover X.group X.disjoint

/-- Compactness and the quotient measure construction give finite native volume. -/
theorem sourceVolume_finite (X : Surface) : IsFiniteMeasure (sourceVolume X) := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  change IsFiniteMeasure (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient)
  rw [← (ThinPartSourceVolume.measurePreserving X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback).map_eq]
  exact Measure.isFiniteMeasure_map (ThinPartAmbientVolume.metricVolume X.group X.disjoint) X.quotient

private def smoothElement (X : Surface) (g : X.carrier → ℝ)
    (hg : ContMDiff P 𝓘(ℝ) ∞ g) :
    ThinPartSourceOperator.operatorDomain X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback (cover X) :=
  ThinPartSourceSmooth.element X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (cover X) g hg

private def smoothTrial (X : Surface) (g : X.carrier → ℝ) (hg : ContMDiff P 𝓘(ℝ) ∞ g) :
    SourceH1 X :=
  ThinPartSourceOperator.h1Lift X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (cover X) (smoothElement X g hg)

private theorem smoothTrial_value_eq (X : Surface) (g : X.carrier → ℝ)
    (hg : ContMDiff P 𝓘(ℝ) ∞ g) :
    sourceValue X (smoothTrial X g hg) = (smoothElement X g hg).val :=
  ThinPartSourceOperator.h1Lift_value X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (cover X) (smoothElement X g hg)

private theorem smoothTrial_value (X : Surface) (g : X.carrier → ℝ)
    (hg : ContMDiff P 𝓘(ℝ) ∞ g) : sourceValue X (smoothTrial X g hg) =ᵐ[sourceVolume X] g := by
  have hv : (smoothElement X g hg).val = ThinPartSourceSmooth.value
      X.group X.disjoint X.projection X.quotient X.projection_eq X.localDiffeo X.pullback g hg :=
    ThinPartSourceSmooth.element_value X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback (cover X) g hg
  rw [smoothTrial_value_eq, hv]
  exact ThinPartSourceSmooth.value_ae X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback g hg

private theorem gradient_eq_smooth (X : Surface) (g : X.carrier → ℝ)
    (hg : ContMDiff P 𝓘(ℝ) ∞ g) :
    (fun x => TauCeti.Manifold.mgradient P g x) =
      ThinPartSourceSmooth.gradient X.group X.disjoint X.quotient g := by
  apply ThinPartSourceSmooth.gradient_unique X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback g hg
  intro x v
  exact TauCeti.Manifold.inner_mgradient v

private theorem smoothTrial_dirichlet (X : Surface) (g : X.carrier → ℝ)
    (hg : ContMDiff P 𝓘(ℝ) ∞ g) :
    sourceDirichlet X (smoothTrial X g hg) (smoothTrial X g hg) =
      ∫ x, ‖TauCeti.Manifold.mgradient P g x‖ ^ 2 ∂sourceVolume X := by
  let L := ThinPartSourceOperator.laplace X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (cover X)
  let u := smoothElement X g hg
  have hw : sourceDirichlet X (smoothTrial X g hg) (smoothTrial X g hg) =
      inner ℝ (L u) (sourceValue X (smoothTrial X g hg)) :=
    ThinPartSourceOperator.laplace_weak X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback (cover X) u (smoothTrial X g hg)
  rw [hw, smoothTrial_value_eq]
  have he := ThinPartSourceSmooth.energy_formula X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (cover X) g hg
  refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  exact congrArg (fun v : TangentSpace P x => ‖v‖ ^ 2)
    (congrFun (gradient_eq_smooth X g hg) x).symm

/-- The literal round coordinates, admitted to the full native scalar H¹ domain. -/
def coordinateTrial (X : Surface) (f : X.carrier → RoundSphere)
    (hf : ContMDiff P (𝓡 2) ∞ f) (i : Fin 3) : SourceH1 X :=
  smoothTrial X (coordinate f i) (coordinate_smooth hf i)

theorem coordinateTrial_value {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) (i : Fin 3) :
    sourceValue X (coordinateTrial X f hf i) =ᵐ[sourceVolume X] coordinate f i :=
  smoothTrial_value X (coordinate f i) (coordinate_smooth hf i)

theorem coordinateTrial_dirichlet {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) (i : Fin 3) :
    sourceDirichlet X (coordinateTrial X f hf i) (coordinateTrial X f hf i) =
      ∫ x, ‖TauCeti.Manifold.mgradient P (coordinate f i) x‖ ^ 2 ∂sourceVolume X :=
  smoothTrial_dirichlet X (coordinate f i) (coordinate_smooth hf i)

end Bolza.PaperSkeleton.YangYau.DegreeEnergyNative

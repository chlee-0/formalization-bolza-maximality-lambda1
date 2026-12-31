/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.WeakGradient
public import Bolza.ThinPartMetricWeakForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.ThinBalancedCut.AssemblyTrial

open Bundle MeasureTheory
open scoped Manifold InnerProductSpace
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinBalancedCut.Distance ThinPartFermi

local notation "P" => 𝓘(ℝ, Plane)
local notation "W" => (373 / 500 : ℝ)

abbrev SourceH1 (X : Surface) :=
  ThinPartSourceH1.ScalarH1 X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint)

abbrev sourceValue (X : Surface) (u : SourceH1 X) :
    Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient) :=
  ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint) u

abbrev sourceDirichlet (X : Surface) (u v : SourceH1 X) : ℝ :=
  ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint) u v

private theorem volume_eq (X : Surface) : PaperSkeleton.Model.volume X =
    ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
  ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback

/-- An admitted side trial with the weak gradient supplied for its literal profile. -/
structure Trial {X : Surface} (c : BalancedCut X) (b : Bool) where
  h1 : SourceH1 X
  gradient : X.carrier → Plane
  weakGradient : letI := regularMetric X
    ThinPartMetricWeakForm.IsWeakGradient X.group X.disjoint X.quotient
      (sourceValue X h1) gradient
  value_ae : sourceValue X h1 =ᵐ[ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient]
    sideTrial c b W
  norm_eq : ‖sourceValue X h1‖ = ‖sideTrialLp c b W‖
  gradient_zero : ∀ᵐ y ∂PaperSkeleton.Model.volume X, y ∉ c.side b → gradient y = 0
  gradient_bound : ∀ᵐ y ∂PaperSkeleton.Model.volume X, @norm (TangentSpace P y) _ (gradient y) ^ 2 ≤
    ThinBalancedCut.Mass.sideEnergyDensity c b W y

private theorem trial_at_source_measure {X : Surface} (c : BalancedCut X) (b : Bool)
    (m : Measure X.carrier) (hm : m = ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient)
    (u : Lp ℝ 2 m) (V : X.carrier → Plane)
    (hu : u =ᵐ[m] sideTrial c b W)
    (hV : letI := regularMetric X
      ThinPartIntrinsicSpectrum.IsWeakGradient m u V) :
    ∃ w : SourceH1 X,
      (letI := regularMetric X
       ThinPartMetricWeakForm.IsWeakGradient X.group X.disjoint X.quotient
         (sourceValue X w) V) ∧
      (sourceValue X w =ᵐ[ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient]
        sideTrial c b W) ∧ ‖sourceValue X w‖ = ‖u‖ := by
  letI := regularMetric X
  subst m
  have hV' : ThinPartMetricWeakForm.IsWeakGradient X.group X.disjoint X.quotient u V := hV
  let w : SourceH1 X :=
    ⟨u, (ThinPartMetricWeakForm.domain_iff X.group X.disjoint X.quotient X.projection
      X.projection_eq X.localDiffeo X.pullback
      (ThinPartAmbientL2.canonicalCover X.group X.disjoint) u).mpr ⟨V, hV'⟩⟩
  exact ⟨w, hV', hu, rfl⟩

/-- Transport the atlas L2 value and its THIN3 gradient together into the full source H1. -/
theorem trial (X : GenusTwo) (c : BalancedCut X.val) (b : Bool) : Nonempty (Trial c b) := by
  obtain ⟨V, hV⟩ := WeakGradient.sideTrial_weakGradient (S := X) c b
  obtain ⟨u, hu⟩ := trial_at_source_measure c b (PaperSkeleton.Model.volume X.val) (volume_eq X.val)
    (sideTrialLp c b W) V (sideTrialLp_ae c b W) hV.1
  exact ⟨⟨u, V, hu.1, hu.2.1, hu.2.2, hV.2.1, hV.2.2⟩⟩

/-- The form of two admitted trials is the atlas integral of their THIN3 gradients. -/
theorem dirichlet_eq {X : Surface} {c : BalancedCut X} {b d : Bool}
    (u : Trial c b) (v : Trial c d) :
    sourceDirichlet X u.h1 v.h1 =
      ∫ y, @inner ℝ (TangentSpace P y) _ (u.gradient y) (v.gradient y) ∂PaperSkeleton.Model.volume X := by
  letI := regularMetric X
  rw [volume_eq X]
  exact (ThinPartMetricWeakForm.pairing_eq X.group X.disjoint X.quotient X.projection
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint)
    u.h1 v.h1 u.gradient v.gradient u.weakGradient v.weakGradient).symm

/-- The squared metric norm of the chosen weak gradient is atlas-integrable. -/
theorem energy_integrable {X : Surface} {c : BalancedCut X} {b : Bool} (u : Trial c b) :
    Integrable (fun y => @norm (TangentSpace P y) _ (u.gradient y) ^ 2)
      (PaperSkeleton.Model.volume X) := by
  letI := regularMetric X
  rw [volume_eq X]
  exact u.weakGradient.2.1

end Bolza.ThinBalancedCut.AssemblyTrial

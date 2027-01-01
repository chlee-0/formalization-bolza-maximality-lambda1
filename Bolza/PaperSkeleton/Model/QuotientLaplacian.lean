/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.Spectrum
import Bolza.PaperSkeleton.Model.MetricGradient

noncomputable section
open TauCeti.Manifold (mgradient)
open scoped ContDiff Manifold InnerProductSpace
namespace Bolza.PaperSkeleton.Model

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

open Bolza.SmoothMetricTransport

/-- The intrinsic nonnegative Laplacian agrees with the quotient operator. -/
theorem positiveLaplacian_eq (X : Surface) (g : X.carrier → ℝ) (hs : ContMDiff P IR ∞ g) :
    letI := regularMetric X
    (fun y => -TauCeti.Manifold.laplaceBeltrami P g y) = laplacian X g := by
  letI := regularMetric X
  have hgrad : mgradient P g = ThinPartSourceSmooth.gradient X.group X.disjoint X.quotient g := by
    exact ThinPartSourceSmooth.gradient_unique X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback g hs (mgradient P g) (metricGradient_pair g)
  funext y
  rw [TauCeti.Manifold.laplaceBeltrami_def, hgrad]
  rfl

end Bolza.PaperSkeleton.Model

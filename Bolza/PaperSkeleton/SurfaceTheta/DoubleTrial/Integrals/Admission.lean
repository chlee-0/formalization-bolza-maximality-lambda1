/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Surface
public import Bolza.LipschitzNativeH1.Admission

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Admission

open scoped NNReal
open MeasureTheory
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model (regularMetric)
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open DoubleTrial.Descent DoubleTrial.Surface
open LipschitzNativeH1.Admission

/-- Admit the identical copies as a full native H¹ element, retaining the
actual weak gradient and the exact energy formula. -/
theorem surfaceTrial_native_h1 (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f) :
    let X := closedDoubleSurface l t
    let F := surfaceTrial l t f hc
    ∃ u : SourceH1 X,
      (sourceValue X u =ᵐ[sourceVolume X] F) ∧
      (letI := regularMetric X
       ThinPartMetricWeakForm.IsWeakGradient X.group X.disjoint X.quotient
         (sourceValue X u) (gradient F)) ∧
      MemLp (gradientNorm F) 2 (sourceVolume X) ∧
      sourceDirichlet X u u = ∫ y, gradientNorm F y ^ 2 ∂sourceVolume X := by
  obtain ⟨L, hL⟩ := surfaceTrial_lipschitz l t f hc hf
  have hpos : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨u, hu, hG, _, hLp, hE⟩ :=
    lipschitz_native_h1 (closedDoubleSurface l t) (surfaceTrial l t f hc)
      (max 1 L) hpos (hL.weaken (le_max_right _ _))
  exact ⟨u, hu, hG, hLp, hE⟩

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Admission

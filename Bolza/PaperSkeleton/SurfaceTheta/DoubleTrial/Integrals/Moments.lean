/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Surface
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Volume

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Moments

open scoped ENNReal NNReal
open Set MeasureTheory
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPants.Gluing HyperbolicPants.Area
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleArea ThetaFamily.OrbitSurface.DoubleNativeVolume
open DoubleTrial.Surface DoubleTrial.Descent Integrals.Volume

theorem finiteVolume (l : Lengths) (t : Triple) :
    IsFiniteMeasure (PaperSkeleton.Model.volume (closedDoubleSurface l t)) := by
  rw [closedDouble_volume_eq_native]
  let X := closedDoubleSurface l t
  letI : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) := X.quotient.symm.compactSpace
  exact ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)

theorem trial_integrable (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f)
    (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (g ∘ surfaceTrial l t f hc) (PaperSkeleton.Model.volume (closedDoubleSurface l t)) := by
  letI := finiteVolume l t
  obtain ⟨L, hL⟩ := surfaceTrial_lipschitz l t f hc hf
  have hF : Continuous (surfaceTrial l t f hc) := hL.continuous
  exact (hg.comp hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem trial_integral_double (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, g (surfaceTrial l t f hc x) ∂PaperSkeleton.Model.volume (closedDoubleSurface l t)) =
      2 * ∫ p, g (f p) ∂pantsArea (thetaHexagon l) := by
  rw [integral_halves l t (fun x => g (surfaceTrial l t f hc x))
    (trial_integrable l t f hc hf g hg)]
  simp only [half, surfaceTrial_incl, two_mul]

/-- The first moment and the squared mass both double in native area. -/
theorem surfaceTrial_moments (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ((∫ x, surfaceTrial l t f hc x ∂PaperSkeleton.Model.volume (closedDoubleSurface l t)) =
      2 * ∫ p, f p ∂pantsArea (thetaHexagon l)) ∧
    ((∫ x, surfaceTrial l t f hc x ^ 2 ∂PaperSkeleton.Model.volume (closedDoubleSurface l t)) =
      2 * ∫ p, f p ^ 2 ∂pantsArea (thetaHexagon l)) :=
  ⟨trial_integral_double l t f hc hf id continuous_id,
    trial_integral_double l t f hc hf (fun z => z ^ 2) (continuous_id.pow 2)⟩

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Moments

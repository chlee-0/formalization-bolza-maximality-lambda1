/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankFrame
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLiftGerm

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankReflectionFrame

open Filter Complex
open PaperSkeleton.Model (Surface intrinsicPseudoMetric)
open PaperSkeleton.ClosedGeodesicsLoops (projection_local_distance)
open ThinPartFermi (Plane)
open AC0070ThetaDistortionBankFrame (frameOrientation)
open AC0070ThetaDistortionFermiFrame (planeFrame reflectedCoordinates)
open AC0070ThetaDistortionFrames (mirror)
open scoped UpperHalfPlane ComplexConjugate Topology

private theorem mirror_twice (v : ℂ) : mirror (mirror v) = v := by
  change -conj (-conj v) = v
  simp

private theorem orientation_twice (e : Bool) (v : ℂ) :
    frameOrientation e (frameOrientation e v) = v := by
  cases e <;> simp [frameOrientation, mirror_twice]

private theorem orientation_mirror (e : Bool) (v : ℂ) :
    frameOrientation e (mirror v) = mirror (frameOrientation e v) := by
  cases e <;> rfl

private def phaseReflectionD : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem phaseReflection_hasFDerivAt (s : ℝ) (q : Plane) :
    HasFDerivAt (reflectedCoordinates s) phaseReflectionD q :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub (2 * s))

private theorem phaseReflection_in_frame (ell s : ℝ) (q : Plane) (v : ℂ) :
    phaseReflectionD (planeFrame ell q.1 v) =
      planeFrame ell (reflectedCoordinates s q).1 (mirror v) := by
  change (-v.im, -(v.re / (ell * Real.cosh q.1))) =
    (-(-conj v).im, (-conj v).re / (ell * Real.cosh q.1))
  simp only [Complex.neg_im, Complex.conj_im, neg_neg, Complex.neg_re, Complex.conj_re, neg_div]

/-- A reflected phase germ identifies the source reflection in the two
matched frames, in either of their common orientations. -/
theorem reflected_frame_derivative (ell s : ℝ) (q : Plane) (f g : Plane → ℂ) (σ : ℂ → ℂ)
    (C : ℂ →L[ℝ] ℂ) (hσ : HasFDerivAt σ C (f q))
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g (reflectedCoordinates s q))
    (he : σ ∘ f =ᶠ[𝓝 q] g ∘ reflectedCoordinates s)
    (flip : Bool) {α β : ℂ} (hα : α ≠ 0)
    (hFirst : ∀ v, fderiv ℝ f q (planeFrame ell q.1 v) = α * frameOrientation flip v)
    (hSecond : ∀ v, fderiv ℝ g (reflectedCoordinates s q)
      (planeFrame ell (reflectedCoordinates s q).1 v) = β * frameOrientation flip v) (v : ℂ) :
    C v = β * mirror (α⁻¹ * v) := by
  have h := (hσ.comp q hf.hasFDerivAt).fderiv.symm.trans
    ((hg.hasFDerivAt.comp q (phaseReflection_hasFDerivAt s q)).congr_of_eventuallyEq he).fderiv
  let u := frameOrientation flip (α⁻¹ * v)
  have hu := congrArg (fun D : Plane →L[ℝ] ℂ => D (planeFrame ell q.1 u)) h
  simp only [ContinuousLinearMap.comp_apply] at hu
  rw [phaseReflection_in_frame ell s q, hFirst, hSecond, orientation_mirror] at hu
  dsimp only [u] at hu
  rw [orientation_twice, ← mul_assoc, mul_inv_cancel₀ hα, one_mul] at hu
  exact hu

/-- Two lift germs of the same native map agree if they match at the
centre of the germ. The shared projection is locally injective. -/
theorem eventually_eq_at_of_projected_germ {M : Type*} [TopologicalSpace M] (X : Surface)
    {f g : M → ℍ} {x : M} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hx : f x = g x) (he : X.projection ∘ f =ᶠ[𝓝 x] X.projection ∘ g) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, hDist⟩ := projection_local_distance X (g x)
  have hBall := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr : g x ∈ Metric.ball (g x) r)
  have hBall' : Metric.ball (g x) r ∈ 𝓝 (f x) := by rw [hx]; exact hBall
  filter_upwards [hf hBall', hg hBall, he] with v hv hw hp
  have hzero := hDist (f v) hv (g v) hw
  change X.projection (f v) = X.projection (g v) at hp
  rw [hp, (intrinsicPseudoMetric X).edist_self] at hzero
  exact edist_eq_zero.mp hzero.symm

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankReflectionFrame

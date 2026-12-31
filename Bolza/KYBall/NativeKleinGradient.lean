/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinDiskCoframe
import Bolza.KYBall.NativeKleinMetric
import Bolza.KYBall.OctagonTrialC1Admission

/-! Classical gradient readout for the admitted C¹ trial in the marked Klein coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Bolza.KYBall.NativeKleinGradient

open Bundle GluedCurve
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinMetric (point upperPoint metric)
open KleinTrialCoordinateSwap (swap)
open KleinTrialLaplacian (inverseMetricGradient metric_gradient_pairing)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open KleinDensity (d)
open Integrals.KleinFermiChart (toFermi differentiableAt_toFermi)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem point_differentiable (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane}
    (hp : 0 < d p) : MDifferentiableAt P P (point G I) p := by
  have hq : 0 < d (swap p) := by
    change 0 < 1 - p.2 * p.2 - p.1 * p.1
    change 0 < 1 - p.1 * p.1 - p.2 * p.2 at hp
    linarith
  have hψ := (differentiableAt_toFermi _ hq).comp p swap.differentiableAt
  have hL := (ThinPartFermiCovering.lift_analytic 1).mdifferentiable (by simp)
    (toFermi (swap p))
  have hU : MDifferentiableAt P C upperPoint p := hL.comp p hψ.mdifferentiableAt
  have hI := (ThinPartIsometryAnalytic.isometry_analytic I).mdifferentiable (by simp)
    (upperPoint p)
  have hPr := (G.localDiffeo (I (upperPoint p))).contMDiffAt.mdifferentiableAt (by simp)
  exact hPr.comp p (hI.comp p hU)

private theorem differential_surjective (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane}
    (hp : 0 < d p) : Function.Surjective (mfderiv P P (point G I) p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let L : Plane →L[ℝ] Plane := mfderiv P P (point G I) p
  change Function.Surjective L.toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  intro u v huv
  have hzero : L (u - v) = 0 := by
    change L u = L v at huv
    rw [map_sub, huv, sub_self]
  let w := u - v
  have hm := metric G I hp w w
  change @inner ℝ (TangentSpace P (point G I p)) _ (L w) (L w) = _ at hm
  rw [show L w = 0 from hzero, inner_zero_left] at hm
  have hterm : 0 ≤ (p.1 * w.1 + p.2 * w.2) * (p.1 * w.1 + p.2 * w.2) / (d p) ^ 2 :=
    div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hw : w.1 * w.1 + w.2 * w.2 ≤ 0 := by
    by_contra! h
    have hpos := div_pos h hp
    linarith only [hm, hterm, hpos]
  have h₁ : w.1 * w.1 = 0 := by linarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
  have h₂ : w.2 * w.2 = 0 := by linarith [mul_self_nonneg w.1, mul_self_nonneg w.2]
  exact sub_eq_zero.mp (Prod.ext (mul_self_eq_zero.mp h₁) (mul_self_eq_zero.mp h₂))

/-- The assumed classical differential represents the same gradient as
the inverse Klein metric in the marked point map. -/
theorem gradient_eq (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p)
    (g : Space → ℝ) (hg : ContMDiff P IR 1 g) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    ∀ V : TangentSpace P (point G I p),
      (∀ w : Plane, inner ℝ V w =
        NormedSpace.fromTangentSpace (g (point G I p)) (mfderiv P IR g (point G I p) w)) →
      V = mfderiv P P (point G I) p (inverseMetricGradient (g ∘ point G I) p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  intro V hV
  apply ext_inner_right ℝ (E := TangentSpace P (point G I p))
  intro w
  obtain ⟨v, rfl⟩ := differential_surjective G I hp w
  rw [hV, metric G I hp]
  have hread := mfderiv_comp_apply_of_eq p (hg.contMDiffAt.mdifferentiableAt (by simp))
    (point_differentiable G I hp) rfl v
  rw [mfderiv_eq_fderiv] at hread
  change fderiv ℝ (g ∘ point G I) p v = _ at hread
  have hpair := metric_gradient_pairing (g ∘ point G I) p v hp
  rw [KleinDensity.pullback_metric p _ _ hp] at hpair
  exact hread.symm.trans hpair.symm

/-- Read the classical representative of the admitted trial's native weak gradient. -/
theorem c1_gradient_eq (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p)
    (g : Space → ℝ) (hg : ContMDiff P IR 1 g) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
      (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (g ∘ G.quotient))
      (point G I p) =
      mfderiv P P (point G I) p (inverseMetricGradient (g ∘ point G I) p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace Space := CurveTopology.compact_space
  apply gradient_eq G I hp g hg
  exact OctagonTrialC1Admission.c1_gradient_pair G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) g hg (point G I p)

/-- The native Dirichlet pairing of two classical representatives reads
as a test differential applied to the inverse-metric trial gradient. -/
theorem c1_pairing (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p)
    (g t : Space → ℝ) (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    let y := point G I p
    @inner ℝ (TangentSpace P y) _
      (ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
        (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (g ∘ G.quotient)) y :
          TangentSpace P y)
      (ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
        (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (t ∘ G.quotient)) y) =
      fderiv ℝ (t ∘ point G I) p (inverseMetricGradient (g ∘ point G I) p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace Space := CurveTopology.compact_space
  let y := point G I p
  let v := inverseMetricGradient (g ∘ point G I) p
  dsimp only
  rw [c1_gradient_eq G I hp g hg, real_inner_comm]
  have htPair := OctagonTrialC1Admission.c1_gradient_pair G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) t ht y (mfderiv P P (point G I) p v)
  have hchain := mfderiv_comp_apply_of_eq p (ht.contMDiffAt.mdifferentiableAt (by simp))
    (point_differentiable G I hp) rfl v
  rw [mfderiv_eq_fderiv] at hchain
  exact htPair.trans hchain.symm

/-- Read the native pairing of two C¹ gradients in the full disk coframe
over the marked Klein point. -/
theorem c1_pairing_coframe (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p)
    (g t : Space → ℝ) (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    let y := point G I p
    let z := KleinDiskCoframe.diskPoint p
    @inner ℝ (TangentSpace P y) _
      (ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
        (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (g ∘ G.quotient)) y :
          TangentSpace P y)
      (ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
        (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (t ∘ G.quotient)) y) =
      (KleinDiskCoframe.fullCoframe ((g ∘ point G I) ∘ KleinDiskCoframe.diskToKlein) z *
        conj (KleinDiskCoframe.fullCoframe
          ((t ∘ point G I) ∘ KleinDiskCoframe.diskToKlein) z)).re := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  dsimp only
  rw [c1_pairing G I hp g t hg ht]
  have hPoint := point_differentiable G I hp
  have hG := mdifferentiableAt_iff_differentiableAt.mp
    ((hg.contMDiffAt.mdifferentiableAt (by simp)).comp p hPoint)
  have hT := mdifferentiableAt_iff_differentiableAt.mp
    ((ht.contMDiffAt.mdifferentiableAt (by simp)).comp p hPoint)
  rw [KleinDiskCoframe.fullCoframe_pairing_of_klein hp hG.hasFDerivAt hT.hasFDerivAt]
  rw [ThinPartWeightedDivergence.linear_components (fderiv ℝ (t ∘ point G I) p)
    (inverseMetricGradient (g ∘ point G I) p)]
  simp only [inverseMetricGradient, KleinTrialLaplacian.euler, TrialWallLaplacian.gradient,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  rw [ThinPartWeightedDivergence.linear_components (fderiv ℝ (g ∘ point G I) p) p]
  ring

end Bolza.KYBall.NativeKleinGradient

#print axioms Bolza.KYBall.NativeKleinGradient.gradient_eq
#print axioms Bolza.KYBall.NativeKleinGradient.c1_gradient_eq
#print axioms Bolza.KYBall.NativeKleinGradient.c1_pairing
#print axioms Bolza.KYBall.NativeKleinGradient.c1_pairing_coframe

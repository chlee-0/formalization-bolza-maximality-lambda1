/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SurfaceCurvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.AreaResponseCurvatureTest

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

def centered (m : MemberCover G x y hS hs) (a : ℝ) (p : Space) : ℝ :=
  1 - Real.exp (-(2 * m.phi p)) - a

theorem phi_smooth (m : MemberCover G x y hS hs) :
    ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ m.phi := by
  letI := G.metric
  have hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  exact LocalMaximalityCurvePhi.phi_smooth (Surface.localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
    G.compatible G.assembled m.phi hi.2.2.1 G.projection m.prh G.localDiffeo m.smh
    G.pullback m.hgh (T3NativeWPCover.surjective G)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective m.Γh m.prh m.eh m.eph)

private def scalar (a u : ℝ) : ℝ := 1 - Real.exp (-(2 * u)) - a

private theorem scalar_smooth (a : ℝ) : ContDiff ℝ ∞ (scalar a) :=
  (contDiff_const.sub (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg))).sub
    contDiff_const

private theorem scalar_deriv (a u : ℝ) :
    HasDerivAt (scalar a) (2 * Real.exp (-(2 * u))) u := by
  have hlin : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) u := by
    simpa only [id, mul_one, neg_mul] using (hasDerivAt_id u).const_mul (-2 : ℝ)
  have h := ((hasDerivAt_const u (1 : ℝ)).sub hlin.exp).sub (hasDerivAt_const u a)
  have he : 0 - Real.exp (-(2 * u)) * (-2) - 0 = 2 * Real.exp (-(2 * u)) := by ring
  change HasDerivAt (scalar a) (0 - Real.exp (-(2 * u)) * (-2) - 0) u at h
  simpa only [he] using h

theorem smooth_centered (m : MemberCover G x y hS hs) (a : ℝ) :
    Reference.Smooth (centered m a) := by
  have h := (scalar_smooth a).contMDiff.comp (phi_smooth m)
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ThinPartFermi.Plane) ∞ (id : Space → Space) :=
    (ThinPartRealModel.identity_to_real (M := Space)).of_le (by simp)
  exact h.comp hc

def lift (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (a : ℝ) : Reference.H1 G A :=
  Reference.lift G A (centered m a) (smooth_centered m a)

theorem lift_ae (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (a : ℝ) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Reference.value G A (lift A m a) p = centered m a p :=
  T3AxialBaseline.liftSmooth_ae G A (centered m a) (smooth_centered m a)

theorem gradient_centered (m : MemberCover G x y hS hs) (a : ℝ) (p : Space) :
    ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (centered m a) p =
      (2 * Real.exp (-(2 * m.phi p))) •
        ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient m.phi p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  have H := phi_smooth m
  have Hc := (scalar_smooth a).contMDiff.comp H
  symm
  suffices he : (fun q => (2 * Real.exp (-(2 * m.phi q))) •
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient m.phi q) =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (centered m a) from
    congrFun he p
  apply ThinPartSourceSmooth.gradient_unique G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg _ Hc
  intro q u
  rw [real_inner_smul_left, ThinPartSourceSmooth.gradient_pair G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo hg m.phi H]
  have he := mfderiv_comp_apply_of_eq q
    ((scalar_smooth a).contMDiff.mdifferentiable (by simp) (m.phi q))
    (H.mdifferentiable (by simp) q) rfl u
  change mfderiv 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) (scalar a ∘ m.phi) q u =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (scalar a) (m.phi q)
      (mfderiv 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) m.phi q u) at he
  rw [mfderiv_eq_fderiv, (scalar_deriv a (m.phi q)).hasFDerivAt.fderiv] at he
  have hreal := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (scalar a (m.phi q))) he
  simpa [smul_eq_mul, mul_comm] using hreal.symm

end Bolza.KYBall.AreaResponseCurvatureTest

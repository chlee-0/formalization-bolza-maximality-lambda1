/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientFieldLp
import Bolza.SpectralTrace.EigenGradientPatchIntegral
import Bolza.SpectralTrace.EigenGradientFluxDivergence
import Bolza.SpectralTrace.EigenTransportMass

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientWeak

open Bundle Filter GluedCurve MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportChart EigenTransportMass
open EigenGradientChart EigenGradientPatchIntegral EigenGradientField EigenGradientFieldLp EigenGradientFlux EigenGradientFluxDivergence
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

private theorem flux_gradient_pair (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z) :
    letI := gR
    ∀ (u : H) (φ : 𝓓(Ω, ℝ)) (b p : Plane) (_ : p ∈ sheet G z),
      density p * @inner ℝ (TangentSpace P (liftPoint G p)) _
        (grad u (liftPoint G p)) ((fluxTest G z hs φ b).field (liftPoint G p)) =
        φ p * ⟪planarGradient G A z u p, b⟫_ℝ := by
  letI := gR
  intro u φ b p hp
  let q := liftPoint G p
  let c := fluxScalar G z φ q
  let D : ThinPartFermi.Plane →L[ℝ] ThinPartFermi.Plane :=
    mfderiv P P (chart G z).symm (realCoordinates p)
  let V : TangentSpace P q := grad u q
  let W : TangentSpace P q := D (realCoordinates b)
  have hX : (fluxTest G z hs φ b).field q = c • W :=
    congrArg (c • ·) (frame_liftPoint G z p hp (realCoordinates b))
  have hX' := congrArg (fun w : ThinPartFermi.Plane =>
    density p * @inner ℝ (TangentSpace P q) _ V w) hX
  refine hX'.trans ?_
  calc
    _ = density p * (c * inner ℝ V W) :=
      congrArg (density p * ·) (real_inner_smul_right (F := TangentSpace P q) V W c)
    _ = (density p * c) * inner ℝ V W := (mul_assoc _ _ _).symm
    _ = _ := congrArg₂ (· * ·) (fluxScalar_pull G z (φ := φ) hp)
      (planarGradient_pair G A z u p hp b).symm

theorem direction_identity (z : ℍ) (Ω : Opens Plane) (hs : (Ω : Set Plane) ⊆ sheet G z) :
    letI := gR
    ∀ (u : H) (b : Plane) (φ : 𝓓(Ω, ℝ)),
      (∫ p in (Ω : Set Plane), lineDeriv ℝ (φ : Plane → ℝ) p b *
        coordinateLift (fun w => val u (G.projection w)) p) =
      -(∫ p in (Ω : Set Plane), φ p * ⟪planarGradient G A z u p, b⟫_ℝ) := by
  letI := gR
  intro u b φ
  let X := fluxTest G z hs φ b
  let div := ThinPartSourceTests.divergence G.group G.projection G.quotient
  have hh := (ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u).2.2 X
  have hX := fluxTest_tsupport G z hs φ b
  have hleft := integral_on_patch G z hs (fun q => val u q * div X.field q)
    (fun p => lineDeriv ℝ (φ : Plane → ℝ) p b * val u (liftPoint G p)) hh.1.aestronglyMeasurable
    (fun q hq => by
      have hz : div X.field q = 0 := divergence_zero_off G X (fun h => hq (hX h))
      exact (congrArg (val u q * ·) hz).trans (mul_zero _))
    (fun p hp => by
      change density p * (val u (liftPoint G p) * div (fluxTest G z hs φ b).field
        (liftPoint G p)) = _
      rw [mul_comm (val u (liftPoint G p)), ← mul_assoc, fluxTest_divergence G z hs φ b p hp]
      have hline : lineDeriv ℝ (φ : Plane → ℝ) p b = fderiv ℝ (φ : Plane → ℝ) p b :=
        (φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
      exact congrArg (· * val u (liftPoint G p)) hline.symm)
    (fun p hp => by
      rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h => hp (φ.tsupport_subset h)) b, zero_mul])
  have hright := integral_on_patch G z hs
    (fun q => @inner ℝ (TangentSpace P q) _ (grad u q) (X.field q))
    (fun p => φ p * ⟪planarGradient G A z u p, b⟫_ℝ) hh.2.1.aestronglyMeasurable
    (fun q hq => by
      have hz : X.field q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hX h))
      exact (congrArg (fun w : ThinPartFermi.Plane =>
        @inner ℝ (TangentSpace P q) _ (grad u q) w) hz).trans
        (inner_zero_right (𝕜 := ℝ) (E := TangentSpace P q) (grad u q)))
    (flux_gradient_pair G A z hs u φ b)
    (fun p hp => by rw [φ.zero_on_compl hp, Pi.zero_apply, zero_mul])
  exact hleft.symm.trans (hh.2.2.trans (congrArg Neg.neg hright))

/-- The weak derivative on the same compactly contained upper-coordinate patch. -/
theorem planarGradient_weak (z : ℍ) (Ω : Opens Plane)
    (hc : IsCompact (closure (Ω : Set Plane))) (hs : closure (Ω : Set Plane) ⊆ sheet G z) :
    letI := gR
    ∀ u : H, TauCeti.HasWeakFDerivOn volume Ω
      (coordinateLift (fun w => val u (G.projection w)))
      (fun p => innerSL ℝ (planarGradient G A z u p)) := by
  letI := gR
  intro u
  let U := coordinateLift (fun w => val u (G.projection w))
  let d := planarGradient G A z u
  have hΩ : (Ω : Set Plane) ⊆ sheet G z := subset_closure.trans hs
  have hu : MemLp U 2 (volume.restrict (Ω : Set Plane)) := by
    by_cases hn : (Ω : Set Plane).Nonempty
    · exact lift_memLp_patch G (val u) z Ω hc hn hs
    · simpa only [Set.not_nonempty_iff_eq_empty.mp hn, Measure.restrict_empty] using
        (memLp_measure_zero : MemLp U 2 (0 : Measure Plane))
  have hd : MemLp d 2 (volume.restrict (Ω : Set Plane)) :=
    (planarGradient_memLp G A z u).mono_measure (Measure.restrict_mono hΩ le_rfl)
  apply TauCeti.hasWeakFDerivOn_iff.mpr
  intro b
  have hb : MemLp (fun p => ⟪d p, b⟫_ℝ) 2 (volume.restrict (Ω : Set Plane)) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ b).comp_memLp' hd
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable (by norm_num)),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hb.locallyIntegrable (by norm_num)), ?_⟩
  intro φ
  simp only [innerSL_apply_apply]
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ b,
    ← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ]
  simpa only [smul_eq_mul] using direction_identity G A z Ω hΩ u b φ

end Bolza.SpectralTrace.EigenGradientWeak

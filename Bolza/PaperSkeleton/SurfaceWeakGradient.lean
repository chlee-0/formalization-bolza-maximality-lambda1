/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceFluxDivergence
import Bolza.PaperSkeleton.SurfaceGradientLp

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceWeakGradient

open Bundle Filter Function MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff Distributions InnerProductSpace Manifold UpperHalfPlane
open SurfacePatch SurfaceTest SurfaceGradientChart SurfaceGradient SurfaceGradientLp
open SurfaceFlux SurfaceFluxDivergence
open YangYau.ComplexAtlasCharts (realChart)
open SpectralTrace.EigenRegularityCoordinates SpectralTrace.EigenTransportCoordinates
open SpectralTrace.EigenGradientChart (realCoordinates density)

variable (G : Surface) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "μS" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A

private theorem integral_on_patch (z : ℍ) {s : Set Plane} (hs : s ⊆ sheet G z)
    (F : G.carrier → ℝ) (f : Plane → ℝ)
    (hF : AEStronglyMeasurable F μS)
    (hzero : ∀ q ∉ source G z, F q = 0)
    (he : EqOn (fun p => density p * F (chartPoint G z p)) f (sheet G z))
    (hf : ∀ p ∉ s, f p = 0) :
    (∫ q, F q ∂μS) = ∫ p in s, f p := by
  have hμ : Model.volume G = μS :=
    ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback
  have hmeas : AEStronglyMeasurable F ((Model.volume G).restrict (source G z)) := by
    rw [hμ]
    exact hF.restrict
  calc
    _ = ∫ q, F q ∂Model.volume G := by rw [hμ]
    _ = ∫ q in source G z, F q ∂Model.volume G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ p in sheet G z, density p * coordinateLift (F ∘ G.projection) p :=
      source_integral G z F hmeas
    _ = ∫ p in sheet G z, f p := by
      apply setIntegral_congr_fun (sheet_open G z).measurableSet
      intro p hp
      change density p * F (G.projection (UpperHalfPlane.ofComplex (coordinates.symm p))) = f p
      rw [← chart_symm_on_sheet G z hp]
      exact he hp
    _ = ∫ p, f p := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => hf p (fun h => hp (hs h)))
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

private theorem flux_gradient_pair (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z) :
    ∀ (u : H) (φ : 𝓓(Ω, ℝ)) (b p : Plane) (_ : p ∈ sheet G z),
      density p * @inner ℝ (TangentSpace P (chartPoint G z p)) _
        (grad u (chartPoint G z p)) ((fluxTest G z hs φ b).field (chartPoint G z p)) =
        φ p * ⟪planarGradient G A z u p, b⟫_ℝ := by
  intro u φ b p hp
  let q := chartPoint G z p
  let c := fluxScalar G z φ q
  let D : ThinPartFermi.Plane →L[ℝ] ThinPartFermi.Plane :=
    mfderiv P P (realChart G z).symm (realCoordinates p)
  let V : TangentSpace P q := grad u q
  let W : TangentSpace P q := D (realCoordinates b)
  have hX : (fluxTest G z hs φ b).field q = c • W :=
    congrArg (c • ·) (frame_chartPoint G z p hp (realCoordinates b))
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
    ∀ (u : H) (b : Plane) (φ : 𝓓(Ω, ℝ)),
      (∫ p in (Ω : Set Plane), lineDeriv ℝ (φ : Plane → ℝ) p b *
        coordinateLift (val u ∘ G.projection) p) =
      -(∫ p in (Ω : Set Plane), φ p * ⟪planarGradient G A z u p, b⟫_ℝ) := by
  intro u b φ
  let X := fluxTest G z hs φ b
  let div := ThinPartSourceTests.divergence G.group G.projection G.quotient
  have hh := (ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback A u).2.2 X
  have hX := fluxTest_tsupport G z hs φ b
  have hleft := integral_on_patch G z hs (fun q => val u q * div X.field q)
    (fun p => lineDeriv ℝ (φ : Plane → ℝ) p b * coordinateLift (val u ∘ G.projection) p)
    hh.1.aestronglyMeasurable
    (fun q hq => by
      have hz : div X.field q = 0 := divergence_zero_off G X (fun h => hq (hX h))
      exact (congrArg (val u q * ·) hz).trans (mul_zero _))
    (fun p hp => by
      change density p * (val u (chartPoint G z p) * div (fluxTest G z hs φ b).field
        (chartPoint G z p)) = _
      rw [mul_comm (val u (chartPoint G z p)), ← mul_assoc, fluxTest_divergence G z hs φ b p hp]
      have hline : lineDeriv ℝ (φ : Plane → ℝ) p b = fderiv ℝ (φ : Plane → ℝ) p b :=
        (φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
      change fderiv ℝ (φ : Plane → ℝ) p b * val u (chartPoint G z p) =
        lineDeriv ℝ (φ : Plane → ℝ) p b *
          val u (G.projection (UpperHalfPlane.ofComplex (coordinates.symm p)))
      rw [← chart_symm_on_sheet G z hp, hline, chartPoint])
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
    ∀ u : H, TauCeti.HasWeakFDerivOn MeasureTheory.volume Ω
      (coordinateLift (val u ∘ G.projection))
      (fun p => innerSL ℝ (planarGradient G A z u p)) := by
  intro u
  let U := coordinateLift (val u ∘ G.projection)
  let d := planarGradient G A z u
  have hΩ : (Ω : Set Plane) ⊆ sheet G z := subset_closure.trans hs
  have hu : MemLp U 2 (MeasureTheory.volume.restrict (Ω : Set Plane)) := by
    by_cases hn : (Ω : Set Plane).Nonempty
    · have hv : MemLp (val u : G.carrier → ℝ) 2 (Model.volume G) := by
        rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint
          G.projection G.quotient G.projection_eq G.localDiffeo G.pullback]
        exact Lp.memLp (val u)
      exact lift_memLp_patch G hv z Ω hc hn hs
    · simpa only [Set.not_nonempty_iff_eq_empty.mp hn, Measure.restrict_empty] using
        (memLp_measure_zero : MemLp U 2 (0 : Measure Plane))
  have hd : MemLp d 2 (MeasureTheory.volume.restrict (Ω : Set Plane)) :=
    (planarGradient_memLp G A z u).mono_measure (Measure.restrict_mono hΩ le_rfl)
  apply TauCeti.hasWeakFDerivOn_iff.mpr
  intro b
  have hb : MemLp (fun p => ⟪d p, b⟫_ℝ) 2 (MeasureTheory.volume.restrict (Ω : Set Plane)) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ b).comp_memLp' hd
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable (by norm_num)),
      locallyIntegrableOn_of_locallyIntegrable_restrict (hb.locallyIntegrable (by norm_num)), ?_⟩
  intro φ
  simp only [innerSL_apply_apply]
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := MeasureTheory.volume) φ b,
    ← TauCeti.setIntegral_smul_eq_integral_smul (μ := MeasureTheory.volume) φ]
  simpa only [smul_eq_mul] using direction_identity G A z Ω hΩ u b φ

end Bolza.PaperSkeleton.Model.SurfaceWeakGradient

#print axioms Bolza.PaperSkeleton.Model.SurfaceWeakGradient.direction_identity
#print axioms Bolza.PaperSkeleton.Model.SurfaceWeakGradient.planarGradient_weak

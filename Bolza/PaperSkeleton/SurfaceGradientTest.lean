/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceGradient
import Bolza.PaperSkeleton.SurfaceH1Test
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceGradientTest

open Bundle Filter MeasureTheory Set TopologicalSpace Topology
open scoped Bundle ContDiff Distributions Gradient InnerProductSpace Manifold UpperHalfPlane
open SurfacePatch SurfaceTest SurfaceGradientChart SurfaceGradient SurfaceH1Test
open YangYau.ComplexAtlasCharts (realChart)
open YangYau.ComplexAtlasRealCompatibility (realChart_maximal)
open SpectralTrace.EigenRegularityCoordinates SpectralTrace.EigenTransportCoordinates
open SpectralTrace.EigenGradientChart (realCoordinates density)

variable (G : Surface) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "smoothGrad" => ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient

private theorem smoothGrad_zero (g : G.carrier → ℝ) (hg : ContMDiff P IR ∞ g)
    {q : G.carrier} (hq : q ∉ tsupport g) : smoothGrad g q = 0 := by
  have he : g =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hq
  apply ext_inner_right ℝ (E := TangentSpace P q)
  intro b
  have hd₀ : mfderiv P IR (fun _ : G.carrier => (0 : ℝ)) q = 0 := mfderiv_const
  have hd : mfderiv P IR g q = 0 := by
    simpa only [hd₀, ContinuousLinearMap.comp_zero] using he.mfderiv_eq (I := P) (I' := IR)
  have hb : mfderiv P IR g q b = 0 :=
    congrArg (fun T : TangentSpace P q →L[ℝ] TangentSpace IR (g q) => T b) hd
  calc
    _ = (NormedSpace.fromTangentSpace (g q)) (mfderiv P IR g q b) :=
      ThinPartSourceSmooth.gradient_pair G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo G.pullback g hg q b
    _ = 0 := (congrArg (NormedSpace.fromTangentSpace (g q)) hb).trans (map_zero _)
    _ = _ := (inner_zero_left (𝕜 := ℝ) (E := TangentSpace P q) b).symm

theorem test_coordinate_derivative (z : ℍ) {Ω : Opens Plane}
    (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) (p : Plane) (hp : p ∈ sheet G z) (v : B) :
    @inner ℝ (TangentSpace P (chartPoint G z p)) _ (smoothGrad (sourceTest G z φ) (chartPoint G z p))
      (mfderiv P P (realChart G z).symm (realCoordinates p) v) =
      fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm v) := by
  let r := realCoordinates p
  have hr : r ∈ (realChart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  have hg := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hd := ThinPartConformalEnergy.chart_derivative G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback (realChart G z) (realChart_maximal G z)
    (sourceTest G z φ) hg r hr v
  have he : (sourceTest G z φ ∘ (realChart G z).symm) =ᶠ[𝓝 r] (φ ∘ realCoordinates.symm) := by
    filter_upwards [(realChart G z).open_target.mem_nhds hr] with t ht
    rw [chart_target] at ht
    obtain ⟨s, hs', rfl⟩ := ht
    change sourceTest G z φ ((realChart G z).symm (realCoordinates s)) =
      φ (realCoordinates.symm (realCoordinates s))
    rw [chart_symm_on_sheet G z hs', realCoordinates.symm_apply_apply]
    exact sourceTest_pull G z φ hs'
  have hφ₀ : HasFDerivAt (φ : Plane → ℝ) (fderiv ℝ (φ : Plane → ℝ) p)
      (realCoordinates.symm r) := by
    simpa only [r, realCoordinates.symm_apply_apply] using
      (φ.contDiff.differentiable (by simp) p).hasFDerivAt
  have hφ : HasFDerivAt ((φ : Plane → ℝ) ∘ realCoordinates.symm)
      ((fderiv ℝ (φ : Plane → ℝ) p).comp realCoordinates.symm.toContinuousLinearMap) r :=
    hφ₀.comp r realCoordinates.symm.hasFDerivAt
  exact hd.symm.trans
    (congrArg (fun T : B →L[ℝ] ℝ => T v) (he.fderiv_eq.trans hφ.fderiv))

theorem mixed_pointwise (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (u : H) (p : Plane) (hp : p ∈ sheet G z) :
    density p * @inner ℝ (TangentSpace P (chartPoint G z p)) _
      (grad u (chartPoint G z p)) (smoothGrad (sourceTest G z φ) (chartPoint G z p)) =
      ⟪∇ (φ : Plane → ℝ) p, planarGradient G A z u p⟫_ℝ := by
  let q := chartPoint G z p
  let V : TangentSpace P q := grad u q
  let W : TangentSpace P q := smoothGrad (sourceTest G z φ) q
  let D := mfderiv P P (realChart G z) q V
  have hr : realCoordinates p ∈ (realChart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  have hD : mfderiv P P (realChart G z).symm (realCoordinates p) D = V :=
    ThinPartConformalEnergy.inverse_chart_derivative (realChart G z)
      (realChart_maximal G z) (realCoordinates p) hr V
  have hpair : inner ℝ V W = fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm D) :=
    (real_inner_comm (F := TangentSpace P q) W V).trans
      ((congrArg (fun b : B => @inner ℝ (TangentSpace P q) _ W b) hD).symm.trans
        (test_coordinate_derivative G z hs φ p hp D))
  calc
    _ = density p * fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm D) :=
      congrArg (density p * ·) hpair
    _ = fderiv ℝ (φ : Plane → ℝ) p (planarGradient G A z u p) :=
      ((fderiv ℝ (φ : Plane → ℝ) p).map_smul (density p) (realCoordinates.symm D)).symm
    _ = _ := (inner_gradient_left).symm

/-- The mixed native Dirichlet form is the Euclidean weak-gradient pairing
on the patch of the descended compact test. -/
theorem h1Test_energy (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (u : H) (φ : 𝓓(Ω, ℝ)) :
    ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback A u (h1Test G A z hs φ) =
      ∫ p in (Ω : Set Plane), ⟪∇ (φ : Plane → ℝ) p, planarGradient G A z u p⟫_ℝ := by
  let g := sourceTest G z φ
  let F : G.carrier → ℝ :=
    fun q => @inner ℝ (TangentSpace P q) _ (grad u q) (smoothGrad g q)
  let K : Plane → ℝ := fun p => ⟪∇ (φ : Plane → ℝ) p, planarGradient G A z u p⟫_ℝ
  have he : (fun q => @inner ℝ (TangentSpace P q) _ (grad u q) (grad (h1Test G A z hs φ) q))
      =ᵐ[μ] F :=
    (h1Test_gradient_ae G A z hs φ).mono fun q hq =>
      congrArg (fun v => @inner ℝ (TangentSpace P q) _ (grad u q) v) hq
  have hi := (ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback A u (h1Test G A z hs φ)).congr he
  have hμ : Model.volume G = μ :=
    ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback
  have hf : AEStronglyMeasurable F ((Model.volume G).restrict (source G z)) := by
    rw [hμ]
    exact hi.aestronglyMeasurable.restrict
  have hg := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hg0 := sourceTest_tsupport G z φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hz (q : G.carrier) (hq : q ∉ source G z) : F q = 0 := by
    have hz := smoothGrad_zero G g hg (fun h => hq (hg0 h))
    exact (congrArg (fun v : B => @inner ℝ (TangentSpace P q) _ (grad u q) v) hz).trans
      (inner_zero_right (𝕜 := ℝ) (E := TangentSpace P q) (grad u q))
  have hK (p : Plane) (hp : p ∉ (Ω : Set Plane)) : K p = 0 := by
    dsimp only [K]
    rw [TauCeti.gradient_of_notMem_tsupport (fun h => hp (φ.tsupport_subset h)), inner_zero_left]
  have hchart : EqOn (fun p => (1 / height p ^ 2) * coordinateLift (F ∘ G.projection) p)
      K (sheet G z) := by
    intro p hp
    have hq : chartPoint G z p = G.projection (UpperHalfPlane.ofComplex (coordinates.symm p)) :=
      chart_symm_on_sheet G z hp
    change density p * F (G.projection (UpperHalfPlane.ofComplex (coordinates.symm p))) = K p
    rw [← hq]
    exact mixed_pointwise G A z hs φ u p hp
  calc
    _ = ∫ q, F q ∂μ := integral_congr_ae he
    _ = ∫ q, F q ∂Model.volume G := by rw [hμ]
    _ = ∫ q in source G z, F q ∂Model.volume G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p in sheet G z, (1 / height p ^ 2) * coordinateLift (F ∘ G.projection) p :=
      source_integral G z F hf
    _ = ∫ p in sheet G z, K p := setIntegral_congr_fun (sheet_open G z).measurableSet hchart
    _ = ∫ p, K p := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => hK p (fun h => hp (hs h)))
    _ = ∫ p in (Ω : Set Plane), K p := (setIntegral_eq_integral_of_forall_compl_eq_zero hK).symm

end Bolza.PaperSkeleton.Model.SurfaceGradientTest

#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientTest.test_coordinate_derivative
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientTest.mixed_pointwise
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientTest.h1Test_energy

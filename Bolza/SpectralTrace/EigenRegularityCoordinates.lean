/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Bolza.ThinPartFermiVolume

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularityCoordinates

open Filter Function InnerProductSpace Laplacian MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions UpperHalfPlane

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coordinates : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

def height (x : Plane) : ℝ := (coordinates.symm x).im

def upper : Set Plane := {x | 0 < height x}

theorem height_smooth : ContDiff ℝ ∞ height :=
  Complex.imCLM.contDiff.comp coordinates.symm.toContinuousLinearEquiv.contDiff

theorem upper_open : IsOpen upper :=
  isOpen_lt continuous_const height_smooth.continuous

def potential (e : ℝ) (x : Plane) : ℝ := -e / height x ^ 2

theorem potential_smooth (e : ℝ) : ContDiffOn ℝ ∞ (potential e) upper :=
  contDiffOn_const.div (height_smooth.contDiffOn.pow 2)
    (fun x hx => pow_ne_zero _ (ne_of_gt hx))

def coordinateLift (u : ℍ → ℝ) : Plane → ℝ :=
  u ∘ UpperHalfPlane.ofComplex ∘ coordinates.symm

def onUpper (g : Plane → ℝ) : ℍ → ℝ := fun z => g (coordinates (z : ℂ))

/-- The test equation written with the Euclidean Laplacian on the test. -/
def WeakEigenEquation (Ω : Opens Plane) (e : ℝ) (u : Plane → ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    (∫ x in (Ω : Set Plane), Δ (φ : Plane → ℝ) x * u x) =
      ∫ x in (Ω : Set Plane), φ x * (potential e x * u x)

/-- Green's identity and uniqueness of a continuous distribution representative. -/
theorem pointwise_of_smooth_weak {Ω : Opens Plane} (hΩ : (Ω : Set Plane) ⊆ upper)
    {e : ℝ} {g : Plane → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    (hw : WeakEigenEquation Ω e g) :
    EqOn (Δ g) (fun x => potential e x * g x) Ω := by
  apply hg.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume)
    (((potential_smooth e).mono hΩ).continuousOn.mul hg.continuousOn)
  intro φ
  have hl : (∫ x in (Ω : Set Plane), Δ (φ : Plane → ℝ) x * g x) =
      ∫ x, Δ (φ : Plane → ℝ) x * g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [TauCeti.laplacian_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_mul]
  have hr : (∫ x in (Ω : Set Plane), φ x * (potential e x * g x)) =
      ∫ x, φ x * (potential e x * g x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [φ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  simpa only [smul_eq_mul, Pi.mul_apply] using hl.symm.trans ((hw φ).trans hr)

theorem weak_congr {Ω : Opens Plane} {e : ℝ} {u g : Plane → ℝ}
    (h : u =ᵐ[volume.restrict (Ω : Set Plane)] g)
    (hw : WeakEigenEquation Ω e u) : WeakEigenEquation Ω e g := by
  intro φ
  calc
    _ = ∫ x in (Ω : Set Plane), Δ (φ : Plane → ℝ) x * u x :=
      integral_congr_ae (h.symm.mono fun x hx => congrArg (Δ (φ : Plane → ℝ) x * ·) hx)
    _ = ∫ x in (Ω : Set Plane), φ x * (potential e x * u x) := hw φ
    _ = _ := integral_congr_ae (h.mono fun x hx =>
      congrArg (fun a => φ x * (potential e x * a)) hx)

theorem smooth_onUpper {g : Plane → ℝ} (hg : ContDiffOn ℝ ∞ g upper) :
    ContDiffOn ℝ ∞ (onUpper g ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet := by
  have h := hg.comp coordinates.toContinuousLinearEquiv.contDiff.contDiffOn
    (show MapsTo coordinates UpperHalfPlane.upperHalfPlaneSet upper from
      fun w hw => by simpa [upper, height] using hw)
  apply h.congr
  intro w hw
  change g (coordinates ((UpperHalfPlane.ofComplex w : ℍ) : ℂ)) = g (coordinates w)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem smooth_complex_onUpper {g : Plane → ℝ} (hg : ContDiffOn ℝ ∞ g upper) :
    ContDiffOn ℝ ∞
      (EigenfunctionMultiplierDisk.upperCoordinates (fun z => (onUpper g z : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (smooth_onUpper hg)

theorem ae_onUpper {u : ℍ → ℝ} {g : Plane → ℝ}
    (h : coordinateLift u =ᵐ[volume.restrict upper] g) :
    onUpper g =ᵐ[(volume : Measure ℍ)] u := by
  have hpre : coordinates ⁻¹' upper = UpperHalfPlane.upperHalfPlaneSet := by
    ext w
    simp [upper, height, UpperHalfPlane.upperHalfPlaneSet]
  have hcoords := coordinates.measurePreserving.restrict_preimage upper_open.measurableSet
  rw [hpre] at hcoords
  have hcoe : MeasurePreserving UpperHalfPlane.coe
      ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet) := by
    refine ⟨UpperHalfPlane.measurable_coe, ?_⟩
    rw [UpperHalfPlane.measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]
  have H := (hcoords.comp hcoe).quasiMeasurePreserving.ae h
  have hac : (volume : Measure ℍ) ≪ (volume : Measure ℂ).comap UpperHalfPlane.coe := by
    rw [ThinPartFermi.library_volume]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le H] with z hz
  change coordinateLift u (coordinates (z : ℂ)) = g (coordinates (z : ℂ)) at hz
  simpa only [coordinateLift, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
    UpperHalfPlane.ofComplex_apply, onUpper] using hz.symm

private theorem laplacian_complex_onUpper {g : Plane → ℝ}
    (hg : ContDiffOn ℝ ∞ g upper) (z : ℍ) :
    Δ ((fun w => (onUpper g w : ℂ)) ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      (Δ g (coordinates (z : ℂ)) : ℂ) := by
  have hmem : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
  have hcoord : coordinates (z : ℂ) ∈ upper := by
    simpa [upper, height] using z.im_pos
  have hchange :
      ((fun w => (onUpper g w : ℂ)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
        Complex.ofRealCLM ∘ g ∘ coordinates := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hmem] with w hw
    change (g (coordinates ((UpperHalfPlane.ofComplex w : ℍ) : ℂ)) : ℂ) =
      (g (coordinates w) : ℂ)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hg₂ : ContDiffAt ℝ 2 (g ∘ coordinates) (z : ℂ) :=
    ((hg.of_le (by simp)).contDiffAt (upper_open.mem_nhds hcoord)).comp (z : ℂ)
      coordinates.toContinuousLinearEquiv.contDiff.contDiffAt
  calc
    _ = Δ (Complex.ofRealCLM ∘ g ∘ coordinates) (z : ℂ) :=
      (laplacian_congr_nhds hchange).eq_of_nhds
    _ = (Δ (g ∘ coordinates) (z : ℂ) : ℂ) :=
      hg₂.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    _ = _ := by simp only [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]

/-- Multiplication by `-y²` gives the nonnegative hyperbolic sign used by DL3. -/
theorem hyperbolic_of_pointwise {g : Plane → ℝ} {e : ℝ}
    (hg : ContDiffOn ℝ ∞ g upper)
    (he : EqOn (Δ g) (fun x => potential e x * g x) upper) (z : ℍ) :
    TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => (onUpper g w : ℂ)) z =
      (e : ℂ) * (onUpper g z : ℂ) := by
  have hz : coordinates (z : ℂ) ∈ upper := by
    simpa [upper, height] using z.im_pos
  have hreal : -(z.im ^ 2) * Δ g (coordinates (z : ℂ)) = e * onUpper g z := by
    rw [he hz]
    simp only [potential, height, LinearIsometryEquiv.symm_apply_apply, UpperHalfPlane.coe_im, onUpper]
    field_simp [z.im_pos.ne']
    <;> ring
  rw [TauCeti.UpperHalfPlane.hyperbolicLaplacian_apply, laplacian_complex_onUpper hg]
  exact_mod_cast hreal

end Bolza.SpectralTrace.EigenRegularityCoordinates

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceWeakTransport
public import Bolza.LocalMaximalityVolumeDensity
public import Bolza.LocalMaximalitySourceL2
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceWeakInverse
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

variable (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (pr0 : ℍ → M) (e0 : Ambient Γ0 ≃ₜ M)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z) (sm0 : IsLocalDiffeomorph C P ω pr0)
  (hg0 : letI := g0
    ∀ (z : ℍ) (v w : TangentSpace C z),inner ℝ (mfderiv C P pr0 z v) (mfderiv C P pr0 z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (hh : LocalDisjoint Γh) (prh : ℍ → M) (eh : Ambient Γh ≃ₜ M)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z) (smh : IsLocalDiffeomorph C P ω prh)
  (hgh : letI := gh
    ∀ (z : ℍ) (v w : TangentSpace C z),inner ℝ (mfderiv C P prh z v) (mfderiv C P prh z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
set_option quotPrecheck false in
local notation "μ0" => (letI := g0; ThinPartSourceVolume.metricVolume Γ0 h0 e0)
set_option quotPrecheck false in
local notation "μh" => (letI := gh; ThinPartSourceVolume.metricVolume Γh hh eh)

include ep0 sm0 hg0 eph smh hgh in
theorem backward (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (u : Lp ℝ 2 μh) (W : M → Plane)
    (hW : letI := gh; ThinPartSourceH1.WeakIdentity Γh hh prh eh u W) :
    letI := g0
    ThinPartSourceH1.WeakIdentity Γ0 h0 pr0 e0 ((LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm u)
      (fun p => (J p).symm (W p)) := by
  have hrinv : ContMDiff P IR 1 (fun p => (r p)⁻¹) := hr.inv₀ (fun p => (hpos p).ne')
  have hposinv : ∀ p,0<(r p)⁻¹ := fun p => inv_pos.mpr (hpos p)
  have hvolback : μ0=(μh).withDensity (fun p => ENNReal.ofReal ((r p)⁻¹)) := by
    rw [hvol]
    have he : (fun p => ENNReal.ofReal ((r p)⁻¹)) = (fun p => (ENNReal.ofReal (r p))⁻¹) :=
      funext (fun p => ENNReal.ofReal_inv_of_pos (hpos p))
    rw [he]
    exact (LocalMaximalityVolumeDensity.inverse_cancel (fun p => ENNReal.ofReal (r p))
      (ENNReal.measurable_ofReal.comp hr.continuous.measurable)
      (fun p => ne_of_gt (ENNReal.ofReal_pos.mpr (hpos p))) (fun _ => by simp) μ0).symm
  have hK : ∀ p v w,g0.g.inner p ((J p).symm v) w = gh.g.inner p v w := by
    intro p v w
    simpa only [LinearEquiv.apply_symm_apply] using (hJ p ((J p).symm v) w).symm
  letI := g0
  change ThinPartSourceH1.WeakIdentity Γ0 h0 pr0 e0
    (LocalMaximalitySourceL2.equiv hd hc hle0 hleh u) (fun p => (J p).symm (W p))
  exact LocalMaximalitySourceWeakTransport.forward gh g0 Γh hh prh eh eph smh hgh
    Γ0 h0 pr0 e0 ep0 sm0 hg0 (fun p => (r p)⁻¹) hrinv hposinv hvolback
    hd hc hle0 hleh (fun p => (J p).symm.toLinearMap) hK u W hW

include ep0 sm0 hg0 eph smh hgh in
/-- The actual deformed full-H1 selected gradient supplies the inverse weak identity. -/
theorem scalarH1_backward (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (Ah : ThinPartAmbientL2.Cover Γh hh)
    (u : letI := gh; ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah) :
    letI := gh
    let uh := ThinPartSourceH1.value Γh hh prh eh eph smh hgh Ah u
    let Wh := ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah u
    letI := g0
    ThinPartSourceH1.WeakIdentity Γ0 h0 pr0 e0 ((LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm uh)
      (fun p => (J p).symm (Wh p)) := by
  letI := gh
  exact backward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh
    r hr hpos hvol hc hd hleh hle0 J hJ
    (ThinPartSourceH1.value Γh hh prh eh eph smh hgh Ah u)
    (ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah u)
    (ThinPartSourceH1.gradient_spec Γh hh prh eh eph smh hgh Ah u).2.2

end Bolza.LocalMaximalitySourceWeakInverse

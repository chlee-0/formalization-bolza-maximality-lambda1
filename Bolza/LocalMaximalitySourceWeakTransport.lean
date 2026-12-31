/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceDivergenceDensity
public import Bolza.LocalMaximalitySourceL2
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceWeakTransport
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
/-- Transport both actual compact-test integrability clauses and their equality. -/
theorem forward (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞)) (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (u : Lp ℝ 2 μ0) (V : M → Plane)
    (hV : letI := g0; ThinPartSourceH1.WeakIdentity Γ0 h0 pr0 e0 u V) :
    letI := gh
    ThinPartSourceH1.WeakIdentity Γh hh prh eh (LocalMaximalitySourceL2.equiv hc hd hleh hle0 u)
      (fun p => J p (V p)) := by
  let uh := LocalMaximalitySourceL2.equiv hc hd hleh hle0 u
  have hrep : uh =ᵐ[μ0] u := LocalMaximalitySourceL2.equiv_ae_source hc hd hleh hle0 u
  have hm : Measurable r := hr.continuous.measurable
  have mem_scale (F : M → ℝ) : Integrable F μh ↔ Integrable (fun p => r p * F p) μ0 := by
    rw [hvol,integrable_withDensity_iff_integrable_smul' (μ := μ0)
      (f := fun p => ENNReal.ofReal (r p)) (ENNReal.measurable_ofReal.comp hm)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have he : (fun p => (ENNReal.ofReal (r p)).toReal • F p) = (fun p => r p * F p) := by
      funext p
      rw [ENNReal.toReal_ofReal (hpos p).le,smul_eq_mul]
    rw [he]
  have int_scale (F : M → ℝ) : (∫ p,F p ∂μh) = ∫ p,r p * F p ∂μ0 := by
    rw [hvol,integral_withDensity_eq_integral_toReal_smul (μ := μ0)
      (f := fun p => ENNReal.ofReal (r p)) (ENNReal.measurable_ofReal.comp hm)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have he : (fun p => (ENNReal.ofReal (r p)).toReal • F p) = (fun p => r p * F p) := by
      funext p
      rw [ENNReal.toReal_ofReal (hpos p).le,smul_eq_mul]
    rw [he]
  letI := gh
  intro X
  let Xr := LocalMaximalitySourceDivergenceDensity.smulTest r hr X
  let d0 := fun p => ThinPartSourceTests.divergence Γ0 pr0 e0 Xr.field p
  let dh := fun p => ThinPartSourceTests.divergence Γh prh eh X.field p
  have hdiv := LocalMaximalitySourceDivergenceDensity.divergence_scale g0 gh
    Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh r hr hpos hvol X
  change ∀ᵐ p ∂μ0,r p * dh p = d0 p at hdiv
  have hleft : (fun p => r p * (uh p * dh p)) =ᵐ[μ0] (fun p => u p * d0 p) := by
    filter_upwards [hrep,hdiv] with p hu hdivp
    rw [hu,← hdivp]
    ring
  have hpair (p : M) : r p * gh.g.inner p (J p (V p)) (X.field p) =
      g0.g.inner p (V p) (Xr.field p) := by
    rw [hJ]
    change r p * g0.g.inner p (V p) (X.field p) = g0.g.inner p (V p) (r p • X.field p)
    rw [map_smul,smul_eq_mul]
  have hright : (fun p => r p * gh.g.inner p (J p (V p)) (X.field p)) =ᵐ[μ0]
      (fun p => g0.g.inner p (V p) (Xr.field p)) := Filter.Eventually.of_forall hpair
  have h0 := hV Xr
  have h0l : Integrable (fun p => u p * d0 p) μ0 := h0.1
  have h0r : Integrable (fun p => g0.g.inner p (V p) (Xr.field p)) μ0 := h0.2.1
  have hif : Integrable (fun p => uh p * dh p) μh :=
    (mem_scale _).mpr (h0l.congr hleft.symm)
  have hir : Integrable (fun p => gh.g.inner p (J p (V p)) (X.field p)) μh :=
    (mem_scale _).mpr (h0r.congr hright.symm)
  refine ⟨hif,hir,?_⟩
  have hl := int_scale (fun p => uh p * dh p)
  rw [integral_congr_ae hleft] at hl
  have he := int_scale (fun p => gh.g.inner p (J p (V p)) (X.field p))
  rw [integral_congr_ae hright] at he
  exact hl.trans (h0.2.2.trans (congrArg Neg.neg he.symm))

include ep0 sm0 hg0 eph smh hgh in
/-- The baseline source's selected full-H1 gradient supplies the forward weak identity. -/
theorem scalarH1_forward (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0)
    (u : letI := g0; ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) :
    letI := g0
    let u0 := ThinPartSourceH1.value Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u
    let V0 := ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u
    letI := gh
    ThinPartSourceH1.WeakIdentity Γh hh prh eh (LocalMaximalitySourceL2.equiv hc hd hleh hle0 u0)
      (fun p => J p (V0 p)) := by
  letI := g0
  exact forward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh
    r hr hpos hvol hc hd hleh hle0 J hJ
    (ThinPartSourceH1.value Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u)
    (ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u)
    (ThinPartSourceH1.gradient_spec Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u).2.2

end Bolza.LocalMaximalitySourceWeakTransport

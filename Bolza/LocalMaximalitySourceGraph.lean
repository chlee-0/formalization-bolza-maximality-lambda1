/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceEnergy
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceGraph
attribute [local irreducible] ThinPartSourceH1.valueDomain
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
    ∀ (z : ℍ) (v w : TangentSpace C z),@inner ℝ (TangentSpace P (pr0 z)) _ (mfderiv C P pr0 z v) (mfderiv C P pr0 z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (hh : LocalDisjoint Γh) (prh : ℍ → M) (eh : Ambient Γh ≃ₜ M)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z) (smh : IsLocalDiffeomorph C P ω prh)
  (hgh : letI := gh
    ∀ (z : ℍ) (v w : TangentSpace C z),@inner ℝ (TangentSpace P (prh z)) _ (mfderiv C P prh z v) (mfderiv C P prh z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
set_option quotPrecheck false in
local notation "μ0" => (letI := g0; ThinPartSourceVolume.metricVolume Γ0 h0 e0)
set_option quotPrecheck false in
local notation "μh" => (letI := gh; ThinPartSourceVolume.metricVolume Γh hh eh)



/-- Restriction of the same scalar map to the existing actual domains. -/
def algebraic (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 :
    (letI := g0; ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) ≃ₗ[ℝ]
    (letI := gh; ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah) := by
  let D0 : Submodule ℝ (Lp ℝ 2 μ0) := letI := g0
    ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  let Dh : Submodule ℝ (Lp ℝ 2 μh) := letI := gh
    ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah
  have H : D0.map (LocalMaximalitySourceL2.equiv hc hd hleh hle0).toLinearEquiv.toLinearMap = Dh := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (LocalMaximalitySourceEnergy.domain_iff g0 gh
        Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol
        hc hd hleh hle0 J hJ A0 Ah u).mp hu
    · intro hv
      refine ⟨(LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm v,?_,(LocalMaximalitySourceL2.equiv hc hd hleh hle0).apply_symm_apply v⟩
      apply (LocalMaximalitySourceEnergy.domain_iff g0 gh
        Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol
        hc hd hleh hle0 J hJ A0 Ah ((LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm v)).mpr
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv
  exact (LocalMaximalitySourceL2.equiv hc hd hleh hle0).toLinearEquiv.ofSubmodules D0 Dh H

theorem gradient_forward (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 (u : Lp ℝ 2 μ0) (w : Lp ℝ 2 μh)
    (hu : letI := g0; u ∈ ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0)
    (hw : letI := gh; w ∈ ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah)
    (hv : w = LocalMaximalitySourceL2.equiv hc hd hleh hle0 u) :
    ∀ᵐ p ∂μh,
      (letI := gh; ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah ⟨w,hw⟩ p) =
        J p (letI := g0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ p) := by
  have hU : letI := g0; ThinPartSourceH1.IsWeakGradient Γ0 h0 pr0 e0 u
      (ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩) := by
    letI := g0
    exact ThinPartSourceH1.gradient_spec Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩
  have hW := LocalMaximalitySourceEnergy.forward g0 gh
    Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol
    hc hd hleh hle0 (fun p => (J p).toLinearMap) hJ u _ hU
  rw [← hv] at hW
  letI := gh
  exact ThinPartSourceH1.field_unique Γh hh prh eh eph smh hgh Ah ⟨w,hw⟩ _ hW
/-- The inverse selected gradient uses the SAME scalar equivalence's inverse. -/
theorem gradient_backward (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 (w : Lp ℝ 2 μh) (u : Lp ℝ 2 μ0)
    (hw : letI := gh; w ∈ ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah)
    (hu : letI := g0; u ∈ ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0)
    (hv : u = (LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm w) :
    ∀ᵐ p ∂μ0,
      (letI := g0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ p) =
        (J p).symm (letI := gh; ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah ⟨w,hw⟩ p) := by
  have hW : letI := gh; ThinPartSourceH1.IsWeakGradient Γh hh prh eh w
      (ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah ⟨w,hw⟩) := by
    let := gh
    exact ThinPartSourceH1.gradient_spec Γh hh prh eh eph smh hgh Ah ⟨w,hw⟩
  have hU := LocalMaximalitySourceEnergy.backward g0 gh
    Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol
    hc hd hleh hle0 J hJ w _ hW
  rw [← hv] at hU
  let := g0
  exact ThinPartSourceH1.field_unique Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ _ hU
/-- Integrating the actual pairing bound gives a memberwise energy constant. -/
theorem integral_energy
    (hreg0 : letI := g0; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (hregh : letI := gh; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    {mu nu : Measure M} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : nu ≤ c • mu) :
    ∃ K > 0, ∀ (V : M → Plane),
      (@Measurable M (TangentBundle P M) inferInstance (borel _)
        (fun p => (⟨p,J p (V p)⟩ : TangentBundle P M))) →
      Integrable (fun p => g0.g.inner p (V p) (V p)) mu →
      (∫ p, gh.g.inner p (J p (V p)) (J p (V p)) ∂nu) ≤
        (c.toReal * K) * ∫ p, g0.g.inner p (V p) (V p) ∂mu := by
  obtain ⟨K,hK,HK⟩ := LocalMaximalityMetricEnergy.compact_comparison gh g0 hregh hreg0
  refine ⟨K,hK,?_⟩
  intro V hV hE
  have hEj := LocalMaximalityMetricEnergy.square_energy g0 gh hreg0 hregh J hJ hc hle V hV hE
  have H := integral_mono hEj (((hE.smul_measure hc).mono_measure hle).const_mul K)
    (fun p => LocalMaximalityMetricEnergy.pairing_energy g0 gh J hJ K HK p (V p))
  rw [integral_const_mul] at H
  have hn : ∀ᵐ p ∂(c • mu), 0 ≤ g0.g.inner p (V p) (V p) := by
    apply Filter.Eventually.of_forall
    intro p
    let := g0
    exact @real_inner_self_nonneg (TangentSpace P p) _ _ (V p)
  have Hm := integral_mono_measure hle hn (hE.smul_measure hc)
  rw [integral_smul_measure] at Hm
  calc
    _ ≤ K * ∫ p, g0.g.inner p (V p) (V p) ∂nu := H
    _ ≤ K * (c.toReal * ∫ p, g0.g.inner p (V p) (V p) ∂mu) :=
      mul_le_mul_of_nonneg_left Hm hK.le
    _ = _ := by ring
include ep0 sm0 hg0 in
/-- The explicit source graph norm uses its OWN actual metric energy. -/
theorem norm_energy (A0 : ThinPartAmbientL2.Cover Γ0 h0)
    (u : Lp ℝ 2 μ0)
    (hu : letI := g0; u ∈ ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) :
    (letI := g0; @norm (ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) (ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).toNorm ⟨u,hu⟩)^2 =
      ‖u‖^2 + ∫ p, g0.g.inner p
        (letI := g0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ p)
        (letI := g0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ p) ∂μ0 := by
  let := g0
  have H := ThinPartSourceH1.scalar_norm_energy Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩
  change _ = ‖u‖^2 + ∫ p, @inner ℝ (TangentSpace P p) _
    (ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ p)
    (ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩ p) ∂μ0
  simpa only [ThinPartSourceH1.value, real_inner_self_eq_norm_sq] using H

/-- One compact metric pair gives a forward bound in the actual H1 GRAPH norms. -/
theorem graph_bound (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 :
    ∃ B > 0, ∀ (u : Lp ℝ 2 μ0) (w : Lp ℝ 2 μh)
      (hu : letI := g0; u ∈ ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0)
      (hw : letI := gh; w ∈ ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah),
      w = LocalMaximalitySourceL2.equiv hc hd hleh hle0 u →
      (letI := gh; @norm (ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah) (ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah).toNorm ⟨w,hw⟩) ≤
      B * (letI := g0; @norm (ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) (ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).toNorm ⟨u,hu⟩) := by
  have hreg0 := LocalMaximalitySourceEnergy.metric_continuous g0 pr0 sm0 hg0 sp0
  have hregh := LocalMaximalitySourceEnergy.metric_continuous gh prh smh hgh sph
  obtain ⟨K,hK,HK⟩ := integral_energy g0 gh hreg0 hregh
    (fun p => (J p).toLinearMap) hJ hc hleh
  let E := LocalMaximalitySourceL2.equiv hc hd hleh hle0
  let L := ‖E.toContinuousLinearMap‖
  let a := c.toReal * K
  let B := 1 + L + a
  have hL : 0 ≤ L := norm_nonneg _
  have ha : 0 ≤ a := mul_nonneg ENNReal.toReal_nonneg hK.le
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro u w hu hw hv
  let V : M → Plane := letI := g0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩
  let W : M → Plane := letI := gh; ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah ⟨w,hw⟩
  have hV : letI := g0; ThinPartSourceH1.IsWeakGradient Γ0 h0 pr0 e0 u V := by
    let := g0
    exact ThinPartSourceH1.gradient_spec Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 ⟨u,hu⟩
  have hE : Integrable (fun p => g0.g.inner p (V p) (V p)) μ0 := by
    let := g0
    change Integrable (fun p => @inner ℝ (TangentSpace P p) _ (V p) (V p)) μ0
    simpa only [real_inner_self_eq_norm_sq] using hV.2.1
  have hJV := LocalMaximalitySourceMetricAction.source_action_borel g0 gh
    pr0 sm0 hg0 prh smh hgh sp0 sph (fun p => (J p).toLinearMap) hJ V hV.1
  have hgrad := gradient_forward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0
    Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah u w hu hw hv
  have heq : (∫ p, gh.g.inner p (W p) (W p) ∂μh) =
      ∫ p, gh.g.inner p (J p (V p)) (J p (V p)) ∂μh := by
    apply integral_congr_ae
    filter_upwards [hgrad] with p hp
    change W p = J p (V p) at hp
    rw [hp]
  have henergy := HK V hJV hE
  change (∫ p, gh.g.inner p (J p (V p)) (J p (V p)) ∂μh) ≤
    c.toReal * K * ∫ p, g0.g.inner p (V p) (V p) ∂μ0 at henergy
  rw [← heq] at henergy
  have hn0 := norm_energy g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u hu
  have hnh := norm_energy gh Γh hh prh eh eph smh hgh Ah w hw
  have hmass : ‖w‖ ≤ L * ‖u‖ := by
    rw [hv]
    exact E.toContinuousLinearMap.le_opNorm u
  have hmass2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg u))).2 hmass
  rw [mul_pow] at hmass2
  have he0 : 0 ≤ ∫ p, g0.g.inner p (V p) (V p) ∂μ0 := by
    apply integral_nonneg
    intro p
    let := g0
    exact @real_inner_self_nonneg (TangentSpace P p) _ _ (V p)
  have hBL : L^2 ≤ B^2 := by dsimp [B]; nlinarith
  have hBa : a ≤ B^2 := by dsimp [B]; nlinarith [sq_nonneg a]
  have hm := mul_le_mul_of_nonneg_right hBL (sq_nonneg ‖u‖)
  have he := mul_le_mul_of_nonneg_right hBa he0
  have hsq :
      (letI := gh; @norm (ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah) (ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah).toNorm ⟨w,hw⟩)^2 ≤
      (B * (letI := g0; @norm (ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) (ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).toNorm ⟨u,hu⟩))^2 := by
    rw [mul_pow, hn0, hnh]
    change ‖w‖^2 + (∫ p, gh.g.inner p (W p) (W p) ∂μh) ≤
      B^2 * (‖u‖^2 + ∫ p, g0.g.inner p (V p) (V p) ∂μ0)
    dsimp [a] at he
    nlinarith
  have hn0 : 0 ≤ (letI := g0; @norm (ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0)
      (ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).toNorm ⟨u,hu⟩) := by
    let := g0
    exact @norm_nonneg _ (@SeminormedAddCommGroup.toSeminormedAddGroup _ (@NormedAddCommGroup.toSeminormedAddCommGroup _ (ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0))) ⟨u,hu⟩
  have hnh : 0 ≤ (letI := gh; @norm (ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah)
      (ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah).toNorm ⟨w,hw⟩) := by
    let := gh
    exact @norm_nonneg _ (@SeminormedAddCommGroup.toSeminormedAddGroup _ (@NormedAddCommGroup.toSeminormedAddCommGroup _ (ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah))) ⟨w,hw⟩
  exact (sq_le_sq₀ hnh (mul_nonneg hB.le hn0)).1 hsq
/-- The algebraic map has exactly the value of the fixed scalar equivalence. -/
theorem algebraic_value (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 (u : letI := g0; ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) :
    (algebraic g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah u).val = LocalMaximalitySourceL2.equiv hc hd hleh hle0 u.val := rfl

/-- The inverse has exactly the value of the SAME scalar equivalence's inverse. -/
theorem algebraic_symm_value (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 (w : letI := gh; ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah) :
    ((algebraic g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah).symm w).val =
      (LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm w.val := rfl

/-- The inverse bound uses the inverse of the SAME scalar map and both actual graph norms. -/
theorem graph_bound_inverse (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 :
    ∃ B > 0, ∀ (w : Lp ℝ 2 μh) (u : Lp ℝ 2 μ0)
      (hw : letI := gh; w ∈ ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah)
      (hu : letI := g0; u ∈ ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0),
      u = (LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm w →
      (letI := g0; @norm (ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0)
        (ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0).toNorm ⟨u,hu⟩) ≤
      B * (letI := gh; @norm (ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah)
        (ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah).toNorm ⟨w,hw⟩) := by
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
  exact graph_bound gh g0 Γh hh prh eh eph smh hgh Γ0 h0 pr0 e0 ep0 sm0 hg0
    sph sp0 (fun p => (r p)⁻¹) hrinv hposinv hvolback hd hc hle0 hleh
    (fun p => (J p).symm) hK Ah A0
/-- The same-value restriction is a continuous linear equivalence in the ACTUAL graph topologies. -/
def graphEquiv (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 :
  letI := g0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI := gh
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  H0 ≃L[ℝ] Hh := by
  letI := g0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI := gh
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  let e : H0 ≃ₗ[ℝ] Hh := algebraic g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah
  let hF := graph_bound g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah
  let hI := graph_bound_inverse g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah
  let B := Classical.choose hF
  let D := Classical.choose hI
  have HB := (Classical.choose_spec hF).2
  have HD := (Classical.choose_spec hI).2
  have hf : ∀ u : H0, ‖e u‖ ≤ B * ‖u‖ := by
    intro u
    exact HB u.val (e u).val u.property (e u).property (algebraic_value g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah u)
  have hi : ∀ w : Hh, ‖e.symm w‖ ≤ D * ‖w‖ := by
    intro w
    exact HD w.val (e.symm w).val w.property (e.symm w).property (algebraic_symm_value g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah w)
  exact { e with
    continuous_toFun := (e.toLinearMap.mkContinuous B hf).continuous
    continuous_invFun := (e.symm.toLinearMap.mkContinuous D hi).continuous }
/-- Graph-topology packaging keeps the forward scalar values unchanged. -/
theorem graphEquiv_value (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 :
  letI := g0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI := gh
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  ∀ u : H0, (graphEquiv g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah u).val =
    LocalMaximalitySourceL2.equiv hc hd hleh hle0 u.val := by
  letI := g0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI := gh
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  dsimp only
  intro u
  rfl

/-- Graph-topology packaging keeps the inverse scalar values unchanged. -/
theorem graphEquiv_symm_value (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
 :
  letI := g0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI := gh
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  ∀ w : Hh, ((graphEquiv g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ A0 Ah).symm w).val =
    (LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm w.val := by
  letI := g0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hg0 A0
  letI := gh
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hgh Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hgh Ah
  dsimp only
  intro w
  rfl

end Bolza.LocalMaximalitySourceGraph
run_cmd do
  for name in [``Bolza.LocalMaximalitySourceGraph.algebraic,
      ``Bolza.LocalMaximalitySourceGraph.gradient_forward,
      ``Bolza.LocalMaximalitySourceGraph.gradient_backward,
      ``Bolza.LocalMaximalitySourceGraph.integral_energy,
      ``Bolza.LocalMaximalitySourceGraph.norm_energy,
      ``Bolza.LocalMaximalitySourceGraph.graph_bound,
      ``Bolza.LocalMaximalitySourceGraph.algebraic_value,
      ``Bolza.LocalMaximalitySourceGraph.algebraic_symm_value,
      ``Bolza.LocalMaximalitySourceGraph.graph_bound_inverse,
      ``Bolza.LocalMaximalitySourceGraph.graphEquiv,
      ``Bolza.LocalMaximalitySourceGraph.graphEquiv_value,
      ``Bolza.LocalMaximalitySourceGraph.graphEquiv_symm_value] do
    let i ← Lean.getConstInfo name
    if i.type.hasSorry then Lean.throwError m!"{name}: recovery in type"
    match i with
    | .defnInfo t => if t.value.hasSorry then Lean.throwError m!"{name}: recovery in body"
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError "expected def or theorem"

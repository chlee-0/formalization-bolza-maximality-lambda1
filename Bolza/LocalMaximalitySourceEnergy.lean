/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityMetricEnergy
public import Bolza.LocalMaximalitySourceWeakInverse
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceEnergy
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


include sm0 hg0 in
/-- Actual analytic-isometric cover data derive continuous metric sections. -/
theorem metric_continuous (sp0 : Function.Surjective pr0) :
    letI := g0
    IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _) := by
  let := g0
  let := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hg0 sp0
  obtain ⟨G,hG,hGe⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := P)
    (n := ω) (F := Plane) (E := fun p : M => TangentSpace P p)
  exact ⟨G,hG.continuous,hGe⟩

include ep0 sm0 hg0 eph smh hgh in
/-- Actual Borel action, memberwise energy comparison and complete weak identities admit the target weak gradient. -/
theorem forward (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (u : Lp ℝ 2 μ0) (V : M → Plane)
    (hV : letI := g0; ThinPartSourceH1.IsWeakGradient Γ0 h0 pr0 e0 u V) :
    letI := gh
    ThinPartSourceH1.IsWeakGradient Γh hh prh eh (LocalMaximalitySourceL2.equiv hc hd hleh hle0 u)
      (fun p => J p (V p)) := by
  have hB := LocalMaximalitySourceMetricAction.source_action_borel g0 gh
    pr0 sm0 hg0 prh smh hgh sp0 sph J hJ V hV.1
  have hE : Integrable (fun p => g0.g.inner p (V p) (V p)) μ0 := by
    let := g0
    change Integrable (fun p => @inner ℝ (TangentSpace P p) _ (V p) (V p)) μ0
    simpa only [real_inner_self_eq_norm_sq] using hV.2.1
  have hreg0 := metric_continuous g0 pr0 sm0 hg0 sp0
  have hregh := metric_continuous gh prh smh hgh sph
  have hEj := LocalMaximalityMetricEnergy.square_energy g0 gh hreg0 hregh J hJ hc hleh V hB hE
  let := gh
  refine ⟨hB,?_,?_⟩
  · change Integrable (fun p => @inner ℝ (TangentSpace P p) _ (J p (V p)) (J p (V p))) μh at hEj
    simpa only [real_inner_self_eq_norm_sq] using hEj
  · exact LocalMaximalitySourceWeakTransport.forward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0
      Γh hh prh eh eph smh hgh r hr hpos hvol hc hd hleh hle0 J hJ u V hV.2.2

include ep0 sm0 hg0 eph smh hgh in
/-- The inverse uses the same scalar L2 equivalence's inverse and the actual inverse field. -/
theorem backward (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (u : Lp ℝ 2 μh) (W : M → Plane)
    (hW : letI := gh; ThinPartSourceH1.IsWeakGradient Γh hh prh eh u W) :
    letI := g0
    ThinPartSourceH1.IsWeakGradient Γ0 h0 pr0 e0 ((LocalMaximalitySourceL2.equiv hc hd hleh hle0).symm u)
      (fun p => (J p).symm (W p)) := by
  have hB := LocalMaximalitySourceMetricAction.source_inverse_borel g0 gh
    pr0 sm0 hg0 prh smh hgh sp0 sph J hJ W hW.1
  have hE : Integrable (fun p => gh.g.inner p (W p) (W p)) μh := by
    let := gh
    change Integrable (fun p => @inner ℝ (TangentSpace P p) _ (W p) (W p)) μh
    simpa only [real_inner_self_eq_norm_sq] using hW.2.1
  have hreg0 := metric_continuous g0 pr0 sm0 hg0 sp0
  have hregh := metric_continuous gh prh smh hgh sph
  have hK : ∀ p v w,g0.g.inner p ((J p).symm v) w = gh.g.inner p v w := by
    intro p v w
    simpa only [LinearEquiv.apply_symm_apply] using (hJ p ((J p).symm v) w).symm
  have hEj := LocalMaximalityMetricEnergy.square_energy gh g0 hregh hreg0
    (fun p => (J p).symm.toLinearMap) hK hd hle0 W hB hE
  let := g0
  refine ⟨hB,?_,?_⟩
  · change Integrable (fun p => @inner ℝ (TangentSpace P p) _ ((J p).symm (W p)) ((J p).symm (W p))) μ0 at hEj
    simpa only [real_inner_self_eq_norm_sq] using hEj
  · exact LocalMaximalitySourceWeakInverse.backward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0
      Γh hh prh eh eph smh hgh r hr hpos hvol hc hd hleh hle0 J hJ u W hW.2.2

include ep0 sm0 hg0 eph smh hgh in
/-- Both actual full compact-test domains correspond under the one same-value scalar equivalence. -/
theorem domain_iff (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p)))
    {c d : ℝ≥0∞} (hc : c ≠ (⊤ : ℝ≥0∞)) (hd : d ≠ (⊤ : ℝ≥0∞))
    (hleh : μh ≤ c • μ0) (hle0 : μ0 ≤ d • μh)
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    (u : Lp ℝ 2 μ0) :
    (letI := g0; u ∈ ThinPartSourceH1.valueDomain Γ0 h0 pr0 e0 ep0 sm0 hg0 A0) ↔
    (letI := gh; LocalMaximalitySourceL2.equiv hc hd hleh hle0 u ∈
      ThinPartSourceH1.valueDomain Γh hh prh eh eph smh hgh Ah) := by
  constructor
  · intro hu
    let := g0
    obtain ⟨V,hV⟩ := (ThinPartSourceH1.mem_valueDomain_iff Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u).mp hu
    let := gh
    apply (ThinPartSourceH1.mem_valueDomain_iff Γh hh prh eh eph smh hgh Ah _).mpr
    exact ⟨_,forward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh
      sp0 sph r hr hpos hvol hc hd hleh hle0 (fun p => (J p).toLinearMap) hJ u V hV⟩
  · intro hu
    let := gh
    obtain ⟨W,hW⟩ := (ThinPartSourceH1.mem_valueDomain_iff Γh hh prh eh eph smh hgh Ah _).mp hu
    have H := backward g0 gh Γ0 h0 pr0 e0 ep0 sm0 hg0 Γh hh prh eh eph smh hgh
      sp0 sph r hr hpos hvol hc hd hleh hle0 J hJ
      (LocalMaximalitySourceL2.equiv hc hd hleh hle0 u) W hW
    rw [ContinuousLinearEquiv.symm_apply_apply] at H
    let := g0
    exact (ThinPartSourceH1.mem_valueDomain_iff Γ0 h0 pr0 e0 ep0 sm0 hg0 A0 u).mpr ⟨_,H⟩

end Bolza.LocalMaximalitySourceEnergy

run_cmd do
  for name in [``Bolza.LocalMaximalitySourceEnergy.metric_continuous,
      ``Bolza.LocalMaximalitySourceEnergy.forward,
      ``Bolza.LocalMaximalitySourceEnergy.backward,
      ``Bolza.LocalMaximalitySourceEnergy.domain_iff] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"

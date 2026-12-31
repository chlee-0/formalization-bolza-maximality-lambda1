/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceMetricRegularity
public import Bolza.LocalMaximalitySourceRayleigh
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceForms
open Topology Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)

/-- Density conversion acts on a fixed real scalar function. -/
theorem integral_density {X : Type*} [MeasurableSpace X] (m n : Measure X)
    (r : X → ℝ) (hr : Measurable r) (hp : ∀ p,0 < r p)
    (hv : n=m.withDensity (fun p => ENNReal.ofReal (r p))) (f : X → ℝ) :
    (∫ p,f p ∂n) = ∫ p,r p*f p ∂m := by
  rw [hv, integral_withDensity_eq_integral_toReal_smul (μ := m) (f := fun p => ENNReal.ofReal (r p))
    (ENNReal.measurable_ofReal.comp hr) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  funext p
  rw [ENNReal.toReal_ofReal (hp p).le,smul_eq_mul]

/-- Integrability is transported with the same pointwise finite positive density. -/
theorem integrable_density {X : Type*} [MeasurableSpace X] (m n : Measure X)
    (r : X → ℝ) (hr : Measurable r) (hp : ∀ p,0 < r p)
    (hv : n=m.withDensity (fun p => ENNReal.ofReal (r p))) (f : X → ℝ) :
    Integrable f n ↔ Integrable (fun p => r p*f p) m := by
  rw [hv, integrable_withDensity_iff_integrable_smul' (μ := m) (f := fun p => ENNReal.ofReal (r p))
    (ENNReal.measurable_ofReal.comp hr) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun p => (ENNReal.ofReal (r p)).toReal • f p) = (fun p => r p*f p) := by
    funext p
    rw [ENNReal.toReal_ofReal (hp p).le,smul_eq_mul]
  rw [he]

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (gh : RiemannianBundle (fun p : M => TangentSpace P p))
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (hh : LocalDisjoint Γh) (prh : ℍ → M) (eh : Ambient Γh ≃ₜ M)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z) (smh : IsLocalDiffeomorph C P ω prh)
  (hgh : letI := gh
    ∀ (z : ℍ) (v w : TangentSpace C z),@inner ℝ (TangentSpace P (prh z)) _ (mfderiv C P prh z v) (mfderiv C P prh z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Ah : ThinPartAmbientL2.Cover Γh hh)
set_option quotPrecheck false in
local notation "μh" => (letI := gh; ThinPartSourceVolume.metricVolume Γh hh eh)
set_option quotPrecheck false in
local notation "Hh" => (letI := gh; ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hgh Ah)

/-- Mixed mass of arbitrary full-H1 values, with integrability derived from L2. -/
theorem mass_transport (m : Measure M) (r : M → ℝ) (hr : Measurable r) (hp : ∀ p,0<r p)
    (hv : μh=m.withDensity (fun p => ENNReal.ofReal (r p)))
    (u v : M → ℝ) (w z : Hh) (hw : w.val =ᵐ[μh] u) (hz : z.val =ᵐ[μh] v) :
    Integrable (fun p => r p*(u p*v p)) m ∧
    (letI := gh; LocalMaximalitySourceRayleigh.massForm Γh hh prh eh eph smh hgh Ah w z) =
      ∫ p,r p*(u p*v p) ∂m := by
  have heq : (fun p => w.val p*z.val p) =ᵐ[μh] (fun p => u p*v p) := by
    filter_upwards [hw,hz] with p hwp hzp
    rw [hwp,hzp]
  have hi : Integrable (fun p => u p*v p) μh :=
    ((Lp.memLp w.val).integrable_mul (Lp.memLp z.val)).congr heq
  refine ⟨(integrable_density m μh r hr hp hv _).mp hi,?_⟩
  letI := gh
  change inner ℝ w.val z.val = _
  rw [L2.inner_def]
  calc
    _ = ∫ p,u p*v p ∂μh := by
      apply integral_congr_ae
      filter_upwards [hw,hz] with p hwp hzp
      simp [hwp,hzp,RCLike.inner_apply,mul_comm]
    _ = _ := integral_density m μh r hr hp hv _

/-- First moments use actual finite source volume, derived from the compact quotient. -/
theorem mean_transport (m : Measure M) (r : M → ℝ) (hr : Measurable r) (hp : ∀ p,0<r p)
    (hv : μh=m.withDensity (fun p => ENNReal.ofReal (r p)))
    (u : M → ℝ) (w : Hh) (hw : w.val =ᵐ[μh] u) :
    Integrable (fun p => r p*u p) m ∧ (∫ p,w.val p ∂μh)=∫ p,r p*u p ∂m := by
  letI := gh
  letI : CompactSpace (Ambient Γh) := eh.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γh hh (ThinPartIsometryAnalytic.groups_analytic Γh)
  letI : IsFiniteMeasure μh := by
    rw [← ThinPartSourceVolume.map_metricVolume Γh hh prh eh eph smh hgh]
    infer_instance
  have hi : Integrable u μh := ((Lp.memLp w.val).integrable (by norm_num)).congr hw
  refine ⟨(integrable_density m μh r hr hp hv _).mp hi,?_⟩
  calc
    _ = ∫ p,u p ∂μh := integral_congr_ae hw
    _ = _ := integral_density m μh r hr hp hv _

/-- The density-weighted mixed pairing follows from the actual metric duality. -/
theorem weighted_pairing (g0 : RiemannianBundle (fun p : M => TangentSpace P p))
    (r : M → ℝ) (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w) (p : M) (v w : Plane) :
    r p*gh.g.inner p (J p v) (J p w) = g0.g.inner p (r p • J p v) w := by
  have H : gh.g.inner p (J p v) (J p w)=g0.g.inner p (J p v) w := by
    calc
      _ = gh.g.inner p (J p w) (J p v) := gh.g.symm p _ _
      _ = g0.g.inner p w (J p v) := hJ p _ _
      _ = _ := g0.g.symm p _ _
  rw [H]
  letI := g0
  change _ = @inner ℝ (TangentSpace P p) _ (r p • J p v) w
  rw [real_inner_smul_left]
  rfl

/-- Mixed Dirichlet energy for the actual full source graph, including weighted integrability.
Chosen-gradient equalities are used in their OWN target measure before density conversion. -/
theorem energy_transport (sph : Function.Surjective prh)
    (g0 : RiemannianBundle (fun p : M => TangentSpace P p))
    (m : Measure M) (r : M → ℝ) (hr : Measurable r) (hp : ∀ p,0<r p)
    (hv : μh=m.withDensity (fun p => ENNReal.ofReal (r p)))
    (J : M → Plane ≃ₗ[ℝ] Plane)
    (hJ : ∀ p v w,gh.g.inner p (J p v) w = g0.g.inner p v w)
    (V W : M → Plane) (w z : Hh)
    (hw : ∀ᵐ p ∂μh,(letI := gh;ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah w p)=J p (V p))
    (hz : ∀ᵐ p ∂μh,(letI := gh;ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah z p)=J p (W p)) :
    Integrable (fun p => g0.g.inner p (r p • J p (V p)) (W p)) m ∧
    (letI := gh; LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hgh Ah w z)=
      ∫ p,g0.g.inner p (r p • J p (V p)) (W p) ∂m := by
  letI := gh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hgh sph
  have heq : (fun p => @inner ℝ (TangentSpace P p) _ (ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah w p)
      (ThinPartSourceH1.gradient Γh hh prh eh eph smh hgh Ah z p)) =ᵐ[μh]
      (fun p => gh.g.inner p (J p (V p)) (J p (W p))) := by
    filter_upwards [hw,hz] with p hwp hzp
    rw [hwp,hzp]
    rfl
  have hi := (ThinPartSourceOperator.pairing_integrable Γh hh prh eh eph smh hgh Ah w z).congr heq
  have hi' := (integrable_density m μh r hr hp hv _).mp hi
  have he (p : M) := weighted_pairing gh g0 r J hJ p (V p) (W p)
  refine ⟨hi'.congr (Eventually.of_forall he),?_⟩
  rw [LocalMaximalitySourceRayleigh.energy_apply,ThinPartSourceOperator.dirichlet]
  calc
    _ = ∫ p,gh.g.inner p (J p (V p)) (J p (W p)) ∂μh := integral_congr_ae heq
    _ = ∫ p,r p*gh.g.inner p (J p (V p)) (J p (W p)) ∂m := integral_density m μh r hr hp hv _
    _ = _ := integral_congr_ae (Eventually.of_forall he)
end Bolza.LocalMaximalitySourceForms
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceForms.integral_density, ``Bolza.LocalMaximalitySourceForms.integrable_density,
    ``Bolza.LocalMaximalitySourceForms.mass_transport, ``Bolza.LocalMaximalitySourceForms.mean_transport,
    ``Bolza.LocalMaximalitySourceForms.weighted_pairing, ``Bolza.LocalMaximalitySourceForms.energy_transport] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    match i with
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{n}: recovery in proof"
    | _ => Lean.throwError "expected theorem"

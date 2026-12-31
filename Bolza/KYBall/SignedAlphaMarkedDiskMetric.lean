/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedDiskCoframe
import Bolza.KYBall.NativeMarkedTrialAdmission
import Bolza.KYBall.KleinDiskCoframeTransport
import Bolza.WPDiskVolume
import Bolza.KYBall.NativeTrialTestSupport
import Bolza.LocalMaximalityModelGram

/-! The metric factor of the actual marked disk map in a native chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SignedAlphaMarkedDiskMetric

open Bundle Complex GluedCurve CurveAtlas WPNativeBolzaEvaluation
open scoped ContDiff Manifold UpperHalfPlane InnerProductSpace ComplexConjugate
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open OctagonMarkedDeveloping (comparisonIsometry)
open ThinPartCayleySchwarz (fromDisk)
open ThinPartFermiCovering (realTangent)
open LocalConformalFrame (coordinates metric_apply)
open LocalMaximalityCurveCoefficient (localCoefficient)

local notation "Ir" => 𝓘(ℝ, ℂ)
local notation "Cv" => MeasurableFrame.canonicalCover
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (e : ℍ ≃ᵢ ℍ)

private theorem projection_smooth (z : ℍ) : ContMDiffAt Ir Ir ω G.projection z :=
  ThinPartCoverAtlasCompatibility.complex_to_real_at G.projection z
    ((T3NativeWPCover.complex_localDiffeo G).contMDiff z)

theorem diskMap_analytic {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ContMDiffAt Ir Ir ω (diskMap G F e) ζ := by
  let g := e.trans (comparisonIsometry G F)
  let u := fromDisk UpperHalfPlane.I ζ
  have hDisk := WPDiskVolume.fromDisk_real_analyticAt UpperHalfPlane.I ζ hζ
  have hg := ThinPartIsometryAnalytic.isometry_analytic g u
  change ContMDiffAt Ir Ir ω (G.projection ∘ ((g : ℍ → ℍ) ∘ fromDisk UpperHalfPlane.I)) ζ
  exact (projection_smooth G (g u)).comp ζ (hg.comp ζ hDisk)

/-- Both comparison isometries drop out of the pullback of the actual
native metric. -/
theorem diskMap_metric {ζ : ℂ} (hζ : ‖ζ‖ < 1) (v w : ℂ) :
    G.metric.g.inner (diskMap G F e ζ)
        (mfderiv Ir Ir (diskMap G F e) ζ v) (mfderiv Ir Ir (diskMap G F e) ζ w) =
      WPDiskMeanValue.density ζ * (v.re * w.re + v.im * w.im) := by
  let g := e.trans (comparisonIsometry G F)
  let u := fromDisk UpperHalfPlane.I ζ
  let k := (g : ℍ → ℍ) ∘ fromDisk UpperHalfPlane.I
  have hDisk := (WPDiskVolume.fromDisk_real_analyticAt UpperHalfPlane.I ζ hζ).mdifferentiableAt (by simp)
  have hg := (ThinPartIsometryAnalytic.isometry_analytic g).mdifferentiable (by simp) u
  have hk := hg.comp ζ hDisk
  have hPr := (projection_smooth G (k ζ)).mdifferentiableAt (by simp)
  change G.metric.g.inner (G.projection (k ζ))
      (mfderiv Ir Ir (G.projection ∘ k) ζ v) (mfderiv Ir Ir (G.projection ∘ k) ζ w) = _
  rw [mfderiv_comp_apply_of_eq ζ hPr hk rfl v, mfderiv_comp_apply_of_eq ζ hPr hk rfl w,
    G.pullback]
  have hK (a : ℂ) : mfderiv Ir Ir k ζ a =
      mfderiv Ir Ir g u (mfderiv Ir Ir (fromDisk UpperHalfPlane.I) ζ a) :=
    mfderiv_comp_apply_of_eq ζ hg hDisk rfl a
  rw [hK v, hK w]
  change ThinPartFermi.upperMetric (g u)
      (realTangent (g u) (mfderiv Ir Ir g u (mfderiv Ir Ir (fromDisk UpperHalfPlane.I) ζ v)))
      (realTangent (g u) (mfderiv Ir Ir g u (mfderiv Ir Ir (fromDisk UpperHalfPlane.I) ζ w))) = _
  rw [ThinPartIsometryAnalytic.tangent_metric]
  exact WPDiskVolume.cayley_metric UpperHalfPlane.I ζ v w hζ

variable {ζ : ℂ} (hζ : ‖ζ‖ < 1) (side : Bool) (k : Kind)
variable (hq : (diskMap G F e ζ) ∈ (chart side k).source) {m : ℂ}
variable (hm : HasDerivAt ((chart side k : Space → ℂ) ∘ diskMap G F e) m ζ)

include hζ hq hm in
private theorem coordinate_velocity (v : ℂ) :
    coordinates side k (diskMap G F e ζ) hq (mfderiv Ir Ir (diskMap G F e) ζ v) = m * v := by
  have hc := (mdifferentiable_of_mem_atlas (I := Ir) (chart_mem side k)).mdifferentiableAt hq
  have hd := mvfderiv_comp_apply_of_eq ζ hc ((diskMap_analytic G F e hζ).mdifferentiableAt (by simp)) rfl v
  rw [mvfderiv_eq_fderiv, hm.complexToReal_fderiv.fderiv] at hd
  change m * v = coordinates side k (diskMap G F e ζ) hq (mfderiv Ir Ir (diskMap G F e) ζ v) at hd
  exact hd.symm

include hζ hq hm in
/-- The graph-metric premise for the signed field comes from the
actual disk map and its affine-coordinate derivative. -/
theorem chart_metric_factor :
    G.rho side k ⟨(diskMap G F e ζ), hq⟩ * normSq m * ((1 - ‖ζ‖ ^ 2) / 2) ^ 2 = 1 := by
  have h := diskMap_metric G F e hζ 1 1
  rw [G.assembled, FrameChange.assembledMetric_in_chart Cv G.rho G.compatible side k (diskMap G F e ζ) hq,
    metric_apply, coordinate_velocity G F e hζ side k hq hm, mul_one,
    real_inner_self_eq_norm_sq, ← normSq_eq_norm_sq] at h
  simp only [one_re, one_im, mul_one, mul_zero, add_zero] at h
  rw [h, WPDiskMeanValue.density]
  have hsq : ‖ζ‖ ^ 2 < 1 := by
    simpa using (pow_lt_pow_left₀ hζ (norm_nonneg ζ) (by decide : 2 ≠ 0))
  field_simp [sub_ne_zero.mpr (ne_of_gt hsq)] <;> ring

include hζ hq hm in
/-- A native tangent whose pairings are the two disk partial derivatives
has the corresponding half-coframe value in the graph chart. -/
theorem chart_halfGradient {f : ℂ → ℝ} (V : TangentSpace Ir (diskMap G F e ζ))
    (hPair : ∀ w : ℂ, G.metric.g.inner (diskMap G F e ζ) V (mfderiv Ir Ir (diskMap G F e) ζ w) =
      fderiv ℝ f ζ w) :
    localCoefficient G.rho side k (diskMap G F e ζ) hq V =
      (KleinDiskCoframe.fullCoframe f ζ / 2) * KleinDiskCoframeTransport.phase m := by
  let s := (1 - ‖ζ‖ ^ 2) / 2
  let w := coordinates side k (diskMap G F e ζ) hq V
  let rho := G.rho side k ⟨(diskMap G F e ζ), hq⟩
  have hs : 0 < s := by
    have hb : ‖ζ‖ ^ 2 < 1 := by
      simpa using (pow_lt_pow_left₀ hζ (norm_nonneg ζ) (by decide : 2 ≠ 0))
    dsimp only [s]
    linarith
  have hMetric : rho * normSq m * s ^ 2 = 1 := chart_metric_factor G F e hζ side k hq hm
  have hNonzero : m ≠ 0 := by
    intro h
    simp [h] at hMetric
  have eval (v : ℂ) : fderiv ℝ f ζ v = rho * (w.re * (m * v).re + w.im * (m * v).im) := by
    rw [← hPair, G.assembled, FrameChange.assembledMetric_in_chart Cv G.rho G.compatible side k (diskMap G F e ζ) hq,
      metric_apply, coordinate_velocity G F e hζ side k hq hm]
    change rho * inner ℝ w (m * v) = _
    simp only [Complex.inner, Complex.mul_re, conj_re, conj_im]
    ring
  have ha : fderiv ℝ f ζ 1 = rho * (w.re * m.re + w.im * m.im) := by
    simpa only [mul_one] using eval 1
  have h := KleinDiskCoframeTransport.graph_halfGradient rho s m w
    (fderiv ℝ f ζ 1) (fderiv ℝ f ζ I) (G.positive side k _) hs hNonzero hMetric ha (eval I)
  change ((Real.sqrt rho / 2 : ℝ) : ℂ) * conj w = _
  rw [h]
  unfold KleinDiskCoframe.fullCoframe
  rw [normSq_eq_norm_sq]

include hζ hq hm in
/-- For a C¹ scalar the graph-chart covector is the half-coframe
derivative of that very scalar along the marked disk. -/
theorem c1_halfGradient (t : Space → ℝ) (ht : ContMDiff P IR 1 t) :
    localCoefficient G.rho side k (diskMap G F e ζ) hq
        (LocalMaximalityModelMetric.tangentEquiv (diskMap G F e ζ)
          (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient t (diskMap G F e ζ))) =
      (KleinDiskCoframe.fullCoframe (t ∘ diskMap G F e) ζ / 2) *
        KleinDiskCoframeTransport.phase m := by
  letI : RiemannianBundle (fun y : Space => TangentSpace P y) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace Space := CurveTopology.compact_space
  apply chart_halfGradient G F e hζ side k hq hm
  intro v
  let d := diskMap G F e
  let V := ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient t (diskMap G F e ζ)
  have hAnalytic := diskMap_analytic G F e hζ
  have hd : ContMDiffAt Ir P ω d ζ :=
    ThinPartRealModel.identity_to_real.contMDiffAt.comp ζ hAnalytic
  have hConvert := LocalMaximalityModelGram.derivative d ζ hAnalytic v
  have ht' := (ht (diskMap G F e ζ)).mdifferentiableAt (by norm_num)
  have hComp := mfderiv_comp_apply_of_eq ζ ht' (hd.mdifferentiableAt (by simp)) rfl v
  rw [mfderiv_eq_fderiv] at hComp
  have hGrad := OctagonTrialC1Admission.c1_gradient_pair G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) t ht (diskMap G F e ζ) (mfderiv Ir P d ζ v)
  have hInner := LocalMaximalityModelMetric.inner_eq (gC := G.metric)
    (diskMap G F e ζ) V (mfderiv Ir P d ζ v)
  rw [hConvert] at hInner
  rw [← hInner]
  exact hGrad.trans hComp.symm

include hζ hq hm in
/-- A C¹ scalar's native gradient square is the squared norm of its
full disk-coframe derivative at the marked disk point. -/
theorem c1_gradient_normSq (t : Space → ℝ) (ht : ContMDiff P IR 1 t) :
    let y := diskMap G F e ζ
    let v := LocalMaximalityModelMetric.tangentEquiv y
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient t y)
    G.metric.g.inner y v v = normSq (KleinDiskCoframe.fullCoframe (t ∘ diskMap G F e) ζ) := by
  letI : RiemannianBundle (fun y : Space => TangentSpace Ir y) := G.metric
  dsimp only
  have hMetric := chart_metric_factor G F e hζ side k hq hm
  have hNonzero : m ≠ 0 := by
    intro h
    simp [h] at hMetric
  rw [← LocalMaximalityCurveCoefficient.local_norm Cv G.rho G.compatible G.assembled side k _ hq,
    c1_halfGradient G F e hζ side k hq hm t ht, ← normSq_eq_norm_sq, normSq_mul,
    KleinDiskCoframeTransport.phase_unit hNonzero, mul_one, normSq_div]
  have hTwo : normSq (2 : ℂ) = 4 := by norm_num [normSq_apply]
  rw [hTwo]
  ring

/-- The marked trial column uses the explicit disk derivative in
the same disk phase as the field. -/
theorem marked_column_halfGradient
    (hc : NativeMarkedClosedChamber.CenterMark F) (hMid : NativeMarkedClosedChamber.MidpointMark F)
    (he : ∀ z, SphereGeneratorAction.coordinates (OctagonMarkedInterior.point G F (e z)) =
      SphereGeneratorAction.coordinates (OctagonMarkedInterior.point G F z))
    {p : ThinPartFermi.Plane} (hp : p ∈ KleinOctagonSquare.triangle)
    (j : Bool) (l : Kind) {b : ℂ}
    (hGraph : diskMap G F e (KleinDiskCoframe.diskPoint p) ∈ (chart j l).source)
    (hDeriv : HasDerivAt ((chart j l : Space → ℂ) ∘ diskMap G F e) b
      (KleinDiskCoframe.diskPoint p)) (i : Fin 3) :
    let y₀ := diskMap G F e (KleinDiskCoframe.diskPoint p)
    localCoefficient G.rho j l y₀ hGraph
        (LocalMaximalityModelMetric.tangentEquiv y₀
          (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
            (NativeMarkedTrialC1.trial G F hc hMid (i + 1)) y₀)) =
      (NativeMarkedDiskCoframe.fullTrial p i / 2) * KleinDiskCoframeTransport.phase b := by
  dsimp only
  have hDisk : ‖KleinDiskCoframe.diskPoint p‖ < 1 := by
    rw [← OctagonKleinCayley.cayley_reflectedLift p (KleinOctagonMirrorBijection.triangle_d_pos hp)]
    exact ThinPartCayleySchwarz.toDisk_lt _ _
  rw [c1_halfGradient G F e hDisk j l hGraph hDeriv _
    (NativeMarkedTrialAdmission.contMDiff_trial G F hc hMid (i + 1)),
    NativeMarkedDiskCoframe.fullTrial_readout G F hc hMid e he hp i]

end Bolza.KYBall.SignedAlphaMarkedDiskMetric

#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.diskMap_analytic
#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.diskMap_metric
#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.chart_metric_factor
#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.chart_halfGradient
#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.c1_halfGradient
#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.marked_column_halfGradient
#print axioms Bolza.KYBall.SignedAlphaMarkedDiskMetric.c1_gradient_normSq

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.HarmonicModel
import Bolza.ThinPartNativeClassification
import Bolza.LocalMaximalityChartTangent
import Bolza.T3NativeWPGram

/-! Orientation of the actual deformed member deck action. The source form is
the area form of the supplied reference conformal metric on `GluedCurve.Space`.
Only its continuity, alternation and nonvanishing enter the deck argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.FamilyPorts.NativeMemberOrientation437

open Bundle GluedCurve CurveAtlas ThinPartFermi ThinPartSourceOrientation
open WPNativeBolzaEvaluation LocalMaxTopComponents PaperSkeleton.Reference
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private def chartCoordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) : TangentSpace P p ≃L[ℝ] ℂ :=
  (LocalMaximalityModelMetric.tangentEquiv p).trans (LocalConformalFrame.coordinates i k p hp)

private def chartForm (G : Geometry) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) : TangentSpace P p →ₗ[ℝ] TangentSpace P p →ₗ[ℝ] ℝ :=
  let e := (chartCoordinates i k p hp).trans Complex.equivRealProdCLM
  G.rho i k ⟨p, hp⟩ • areaBilin.compl₁₂ e.toLinearMap e.toLinearMap

private theorem cross_mul (d z w : ℂ) :
    cross (Complex.equivRealProdCLM (d * z)) (Complex.equivRealProdCLM (d * w)) =
      ‖d‖ ^ 2 * cross (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM w) := by
  rw [Complex.sq_norm]
  change (d * z).re * (d * w).im - (d * z).im * (d * w).re =
    Complex.normSq d * (z.re * w.im - z.im * w.re)
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private theorem chartForm_agrees (G : Geometry) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source)
    (v w : TangentSpace P p) : chartForm G i k p hp v w = chartForm G j l p hq v w := by
  let V := LocalMaximalityModelMetric.tangentEquiv p v
  let W := LocalMaximalityModelMetric.tangentEquiv p w
  change G.rho i k ⟨p, hp⟩ * cross
      (Complex.equivRealProdCLM (LocalConformalFrame.coordinates i k p hp V))
      (Complex.equivRealProdCLM (LocalConformalFrame.coordinates i k p hp W)) =
    G.rho j l ⟨p, hq⟩ * cross
      (Complex.equivRealProdCLM (LocalConformalFrame.coordinates j l p hq V))
      (Complex.equivRealProdCLM (LocalConformalFrame.coordinates j l p hq W))
  rw [FrameChange.coordinates_change i j k l p hp hq V,
    FrameChange.coordinates_change i j k l p hp hq W, cross_mul,
    G.compatible i j k l p hp hq, mul_assoc]

private def curveForm (G : Geometry) (p : Space) :
    TangentSpace P p →ₗ[ℝ] TangentSpace P p →ₗ[ℝ] ℝ :=
  chartForm G (Classical.choose (cover p)) (Classical.choose (Classical.choose_spec (cover p))) p
    (Classical.choose_spec (Classical.choose_spec (cover p)))

private theorem curveForm_apply (G : Geometry) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v w : TangentSpace P p) :
    curveForm G p v w = G.rho i k ⟨p, hp⟩ *
      cross (Complex.equivRealProdCLM (chartCoordinates i k p hp v))
        (Complex.equivRealProdCLM (chartCoordinates i k p hp w)) :=
  chartForm_agrees G _ i _ k p _ hp v w

private theorem curveForm_alternating (G : Geometry) (p : Space) (v : TangentSpace P p) :
    curveForm G p v v = 0 := by
  obtain ⟨i, k, hp⟩ := cover p
  rw [curveForm_apply G i k p hp]
  unfold cross
  ring

private theorem curveForm_nonzero (G : Geometry) (p : Space) : curveForm G p ≠ 0 := by
  obtain ⟨i, k, hp⟩ := cover p
  let e := chartCoordinates i k p hp
  intro h
  have hz := congrArg (fun A : TangentSpace P p →ₗ[ℝ] TangentSpace P p →ₗ[ℝ] ℝ =>
    A (e.symm 1) (e.symm Complex.I)) h
  change curveForm G p (e.symm 1) (e.symm Complex.I) = 0 at hz
  rw [curveForm_apply G i k p hp] at hz
  change G.rho i k ⟨p, hp⟩ * cross (Complex.equivRealProdCLM (e (e.symm 1)))
    (Complex.equivRealProdCLM (e (e.symm Complex.I))) = 0 at hz
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hz
  have hzero : G.rho i k ⟨p, hp⟩ = 0 := by
    simpa [cross, Complex.equivRealProdCLM_apply] using hz
  exact (G.positive i k ⟨p, hp⟩).ne' hzero

private theorem chartCoordinates_eq (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v : TangentSpace P p) :
    chartCoordinates i k p hp v = mfderiv C C (chart i k) p
      (mfderiv P C (fun q : Space => q) p v) := by
  change (LocalConformalFrame.coordinates i k p hp)
    ((LocalMaximalityModelMetric.tangentEquiv p).toContinuousLinearMap v) = _
  rw [LocalMaximalityModelMetric.tangentEquiv_coe] <;> rfl

private abbrev PlaneChartTangents (i : Bool) (k : Kind) :=
  {v : TangentBundle P Space // v.proj ∈ (chart i k).source}

private abbrev ChartTangentPairs (i : Bool) (k : Kind) :=
  {a : TangentPair Space // a.val.1.proj ∈ (chart i k).source}

private def chartTangentModel (i : Bool) (k : Kind) (v : PlaneChartTangents i k) : ℂ :=
  chartCoordinates i k v.val.proj v.property v.val.2

private theorem chartTangentModel_continuous (i : Bool) (k : Kind) :
    Continuous (chartTangentModel i k) := by
  let V := {v : TangentBundle C Space // v.proj ∈ (chart i k).source}
  let t := tangentMap P C (fun q : Space => q)
  have ht : Continuous t :=
    (ThinPartRealModel.identity_to_complex (M := Space)).continuous_tangentMap (by simp)
  let t' (v : PlaneChartTangents i k) : V := ⟨t v.val, v.property⟩
  have ht' : Continuous t' := (ht.comp continuous_subtypeVal).subtype_mk _
  have hc := LocalMaximalityChartTangent.coordinates_continuous (chart i k)
    (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k))
  exact (hc.comp ht').congr (fun v => (chartCoordinates_eq i k v.val.proj v.property v.val.2).symm)

private theorem second_mem_chart (i : Bool) (k : Kind) (a : ChartTangentPairs i k) :
    a.val.val.2.proj ∈ (chart i k).source := by
  rw [← a.val.property]
  exact a.property

private theorem chartCoordinates_second (i : Bool) (k : Kind) (a : ChartTangentPairs i k) :
    chartCoordinates i k a.val.val.2.proj (second_mem_chart i k a) a.val.val.2.2 =
      chartCoordinates i k a.val.val.1.proj a.property a.val.val.2.2 := by
  simp only [chartCoordinates_eq]
  exact congrArg (fun p : Space => mfderiv C C (chart i k) p
    (mfderiv P C (fun q : Space => q) p a.val.val.2.2)) a.val.property.symm

private theorem curveForm_continuousOn (G : Geometry) (i : Bool) (k : Kind) :
    ContinuousOn (formEvaluation (curveForm G))
      {a : TangentPair Space | a.val.1.proj ∈ (chart i k).source} := by
  apply continuousOn_iff_continuous_restrict.mpr
  let v (a : ChartTangentPairs i k) : PlaneChartTangents i k := ⟨a.val.val.1, a.property⟩
  let w (a : ChartTangentPairs i k) : PlaneChartTangents i k :=
    ⟨a.val.val.2, second_mem_chart i k a⟩
  have hp : Continuous (fun a : ChartTangentPairs i k =>
      (⟨a.val.val.1.proj, a.property⟩ : FrameRegularity.Patch i k)) :=
    ((FiberBundle.continuous_proj Plane (TangentSpace P : Space → Type)).comp
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _
  have hv : Continuous v :=
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have hw : Continuous w :=
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have hc := chartTangentModel_continuous i k
  have hcv := Complex.equivRealProdCLM.continuous.comp (hc.comp hv)
  have hcw := Complex.equivRealProdCLM.continuous.comp (hc.comp hw)
  have hLocal := ((T3NativeWPGram.rho_continuous G i k).comp hp).mul
    ((hcv.fst.mul hcw.snd).sub (hcv.snd.mul hcw.fst))
  apply hLocal.congr
  intro a
  change G.rho i k ⟨a.val.val.1.proj, a.property⟩ * cross
      (Complex.equivRealProdCLM (chartCoordinates i k a.val.val.1.proj a.property a.val.val.1.2))
      (Complex.equivRealProdCLM (chartCoordinates i k a.val.val.2.proj
        (second_mem_chart i k a) a.val.val.2.2)) =
    curveForm G a.val.val.1.proj a.val.val.1.2 a.val.val.2.2
  rw [curveForm_apply G i k a.val.val.1.proj a.property, chartCoordinates_second i k a]

private theorem curveForm_continuous (G : Geometry) : Continuous (formEvaluation (curveForm G)) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨i, k, ha⟩ := cover a.val.1.proj
  have hp : Continuous (fun b : TangentPair Space => b.val.1.proj) :=
    (FiberBundle.continuous_proj Plane (TangentSpace P : Space → Type)).comp
      (continuous_fst.comp continuous_subtypeVal)
  exact (curveForm_continuousOn G i k).continuousAt
    (((chart i k).open_source.preimage hp).mem_nhds ha)

/-- The chosen member group acts by positive half-plane isometries. Its group
elements are in the actual native deck image of its own projection, by `eph`. -/
theorem member_orientation (B : BolzaWitness)
    {F : WPNativeBeltramiComplex.fields B.geometry.rho}
    (M : RealizedMember B.geometry B.systoleInput F) :
    PaperSkeleton.HarmonicModel.MemberOrientation B M := by
  intro g
  letI := LocalMaximalityModelMetric.bundle (gC := PaperSkeleton.HarmonicModel.memberMetric B M)
  have hm := LocalMaximalityCurveDensityRegularity.cover_isometry
    (PaperSkeleton.HarmonicModel.memberMetric B M) M.cover.prh M.cover.smh M.cover.hgh
  let d : deck M.cover.prh := ⟨(g : ℍ ≃ᵢ ℍ).toHomeomorph, by
    funext z
    change M.cover.prh ((g : ℍ ≃ᵢ ℍ) z) = M.cover.prh z
    rw [← M.cover.eph ((g : ℍ ≃ᵢ ℍ) z), ← M.cover.eph z]
    exact congrArg M.cover.eh ((ThinPartEmbeddedCollar.ambientProjection_eq_iff
      M.cover.Γh z ((g : ℍ ≃ᵢ ℍ) z)).mpr ⟨g, rfl⟩).symm⟩
  let k : ThinPartAnalyticDeck.nativeGroup M.cover.prh M.cover.smh hm := ⟨g.val, ⟨d, by
    apply IsometryEquiv.ext
    intro z
    rfl⟩⟩
  exact ThinPartNativeClassification.source_elementwise_SL2 M.cover.prh M.cover.smh hm
    (curveForm B.geometry) (curveForm_continuous B.geometry) (curveForm_alternating B.geometry)
    (curveForm_nonzero B.geometry) k

end Bolza.FamilyPorts.NativeMemberOrientation437

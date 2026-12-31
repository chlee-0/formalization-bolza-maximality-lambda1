/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeBeltramiComplex
public import Bolza.WPNativeCoverOrientation
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeBolzaEvaluation

def systole : ℝ := 2 * Real.arcosh (1 + Real.sqrt 2)

theorem systole_pos : 0 < systole := by
  unfold systole
  apply mul_pos (by norm_num)
  apply Real.arcosh_pos
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem radius_sq : Real.tanh (systole/4)^2 = Real.sqrt 2 - 1 := by
  let u := Real.arcosh (1+Real.sqrt 2)/2
  have hu : systole/4=u := by dsimp [systole,u]; ring
  have hdouble : Real.cosh (2*u)=1+Real.sqrt 2 := by
    rw [show 2*u=Real.arcosh (1+Real.sqrt 2) by dsimp [u]; ring]
    exact Real.cosh_arcosh (by linarith [Real.sqrt_nonneg (2:ℝ)])
  rw [Real.cosh_two_mul] at hdouble
  have hdiff := Real.cosh_sq_sub_sinh_sq u
  have hc : Real.cosh u ^ 2 = (2+Real.sqrt 2)/2 := by linarith
  have hs : Real.sinh u ^ 2 = Real.sqrt 2/2 := by linarith
  rw [hu,Real.tanh_eq_sinh_div_cosh,div_pow,hs,hc]
  apply (div_eq_iff (by positivity : (2+Real.sqrt 2)/2 ≠ 0)).mpr
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem denominator_factor : 1-(1-Real.tanh (systole/4)^2)^3 = 14*Real.sqrt 2-19 := by
  rw [radius_sq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ^ 3 = 2*Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2*Real.sqrt 2 := by rw [h2]
  nlinarith

theorem sqrt_two_lower : (1.41421356:ℝ) < Real.sqrt 2 := by
  have h0 := Real.sqrt_nonneg (2:ℝ)
  have h2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  nlinarith

theorem scalar_upper :
    3/(4*Real.pi*(1-(1-Real.tanh (systole/4)^2)^3)) ≤ (0.298793:ℝ) := by
  rw [denominator_factor]
  have hr := sqrt_two_lower
  have hp := Real.pi_gt_d6
  have hd : 0 < 14*Real.sqrt 2-19 := by linarith
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) hd)).mpr
  have hm : (3.141592:ℝ)*(14*1.41421356-19) ≤ Real.pi*(14*Real.sqrt 2-19) := by
    apply mul_le_mul hp.le (by linarith) (by norm_num) Real.pi_pos.le
  nlinarith

open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule

/-- The exact geometric data on the existing curve; no systole or evaluation
conclusion is a field. Existence remains the explicit classical input U_B. -/
structure Geometry where
  rho : ∀ i k, FrameRegularity.Patch i k → ℝ
  compatible : FrameChange.Compatible rho
  positive : ∀ i k p, 0 < rho i k p
  measurable : ∀ i k, Measurable (rho i k)
  metric : RiemannianBundle (fun p : Space => TangentSpace Ir p)
  assembled : ∀ p v w, metric.g.inner p v w =
    FrameChange.assembledMetric MeasurableFrame.canonicalCover rho p v w
  group : Subgroup (ℍ ≃ᵢ ℍ)
  disjoint : ThinPartAmbientCharts.LocalDisjoint group
  analytic : ThinPartAmbientCharts.AnalyticAction group
  projection : ℍ → Space
  quotient : ThinPartEmbeddedCollar.Ambient group ≃ₜ Space
  projection_eq : ∀ z, quotient (ThinPartEmbeddedCollar.ambientProjection group z) = projection z
  localDiffeo : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω projection
  pullback : ∀ (z : ℍ) (v w : TangentSpace Ir z),
    metric.g.inner (projection z) (mfderiv Ir Ir projection z v) (mfderiv Ir Ir projection z w) =
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w)
  signBase : ℍ
  signPositive : WPNativeCoverOrientation.globalSign projection signBase = 1

/-- Named classical existence input (c), not a theorem of uniformization. -/
def U_B : Prop := Nonempty Geometry

/-- Named classical manuscript input (a): actual displacement on EVERY witness.
No equality of C1/geodesic systoles or attained infimum is requested. -/
def S_B : Prop := ∀ G : Geometry, ∀ g : G.group, g ≠ 1 → ∀ z : ℍ,
  systole ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)

theorem c1_systole_lower (hS : S_B) (G : Geometry) :
    ENNReal.ofReal systole ≤ ThinPartClosedLoops.c1Systole G.group G.disjoint G.analytic := by
  apply le_sInf
  rintro L ⟨gamma,hg,hcl,hn,rfl⟩
  exact ThinPartClosedLoops.noncontractible_length_lower G.group G.disjoint G.analytic
    systole (hS G) gamma hg hcl hn

/-- BOTH actual native norm dictionaries use the same geometry and derived C1 bound. -/
def normedGroup (hS : S_B) (G : Geometry) :
    NormedAddCommGroup (WPNativeBeltramiComplex.fields G.rho) :=
  WPNativeBeltramiComplex.nativeNormedGroup MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G)

def normedSpace (hS : S_B) (G : Geometry) :
    letI := normedGroup hS G
    NormedSpace ℂ (WPNativeBeltramiComplex.fields G.rho) :=
  WPNativeBeltramiComplex.nativeNormedSpace MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G)

theorem native_area (G : Geometry) :
    LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient =
      LocalMaximalityCurveModelVolume.realAtlasVolume G.metric :=
  LocalMaximalityCurveDensityTransport.sourceVolume_eq_native G.metric G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback

theorem native_norm (hS : S_B) (G : Geometry) (F : WPNativeBeltramiComplex.fields G.rho) :
    letI := normedGroup hS G
    ‖F‖ = Real.sqrt (WPNativeBeltramiField.wpNormSq F.val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)) := by
  letI := normedGroup hS G
  rw [WPNativeBeltramiComplex.norm_native_wp MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G), native_area G]

/-- F-003 on the fixed curve for EVERY geometry witness, with actual admission.
The witness-independent uniqueness statement is not assumed or proved. -/
theorem native_sup_bound (hS : S_B) (G : Geometry) (F : WPNativeBeltramiComplex.fields G.rho) :
    letI := normedGroup hS G
    letI := normedSpace hS G
    (⨆ p, WPNativeBeltramiField.pointNorm F.val G.metric p) ≤
      LocalMaximalityWPNorm.evaluationConstant systole * ‖F‖ := by
  letI := normedGroup hS G
  letI := normedSpace hS G
  exact WPNativeBeltramiComplex.native_sup_bound MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hS G) F

theorem evaluationConstant_sq_upper :
    LocalMaximalityWPNorm.evaluationConstant systole ^ 2 ≤ (0.298793 : ℝ) := by
  rw [LocalMaximalityWPNorm.evaluationConstant_sq systole_pos]
  exact scalar_upper

/-- Two named classical facts suffice for existence of the specified bound on X_B.
No concrete witness of U_B or proof of S_B is supplied by this theorem. -/
theorem F003 (hU : U_B) (hS : S_B) :
    ∃ G : Geometry, letI := normedGroup hS G
      letI := normedSpace hS G
      ∀ F : WPNativeBeltramiComplex.fields G.rho,
        (⨆ p, WPNativeBeltramiField.pointNorm F.val G.metric p) ≤
            LocalMaximalityWPNorm.evaluationConstant systole * ‖F‖ ∧
          LocalMaximalityWPNorm.evaluationConstant systole ^ 2 ≤ (0.298793 : ℝ) := by
  obtain ⟨G⟩ := hU
  exact ⟨G, fun F => ⟨native_sup_bound hS G F, evaluationConstant_sq_upper⟩⟩

end Bolza.WPNativeBolzaEvaluation

run_cmd do
  for n in [
      ``Bolza.WPNativeBolzaEvaluation.systole,
      ``Bolza.WPNativeBolzaEvaluation.systole_pos,
      ``Bolza.WPNativeBolzaEvaluation.radius_sq,
      ``Bolza.WPNativeBolzaEvaluation.denominator_factor,
      ``Bolza.WPNativeBolzaEvaluation.sqrt_two_lower,
      ``Bolza.WPNativeBolzaEvaluation.scalar_upper,
      ``Bolza.WPNativeBolzaEvaluation.U_B,
      ``Bolza.WPNativeBolzaEvaluation.S_B,
      ``Bolza.WPNativeBolzaEvaluation.c1_systole_lower,
      ``Bolza.WPNativeBolzaEvaluation.normedGroup,
      ``Bolza.WPNativeBolzaEvaluation.normedSpace,
      ``Bolza.WPNativeBolzaEvaluation.native_area,
      ``Bolza.WPNativeBolzaEvaluation.native_norm,
      ``Bolza.WPNativeBolzaEvaluation.native_sup_bound,
      ``Bolza.WPNativeBolzaEvaluation.evaluationConstant_sq_upper,
      ``Bolza.WPNativeBolzaEvaluation.F003,
      ``Bolza.WPNativeBolzaEvaluation.Geometry,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.mk,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.rho,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.compatible,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.positive,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.measurable,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.metric,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.assembled,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.group,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.disjoint,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.analytic,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.projection,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.quotient,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.projection_eq,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.localDiffeo,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.pullback,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.signBase,
      ``Bolza.WPNativeBolzaEvaluation.Geometry.signPositive] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeBolzaEvaluation.systole
#print axioms Bolza.WPNativeBolzaEvaluation.systole
#print Bolza.WPNativeBolzaEvaluation.systole_pos
#print axioms Bolza.WPNativeBolzaEvaluation.systole_pos
#print Bolza.WPNativeBolzaEvaluation.radius_sq
#print axioms Bolza.WPNativeBolzaEvaluation.radius_sq
#print Bolza.WPNativeBolzaEvaluation.denominator_factor
#print axioms Bolza.WPNativeBolzaEvaluation.denominator_factor
#print Bolza.WPNativeBolzaEvaluation.sqrt_two_lower
#print axioms Bolza.WPNativeBolzaEvaluation.sqrt_two_lower
#print Bolza.WPNativeBolzaEvaluation.scalar_upper
#print axioms Bolza.WPNativeBolzaEvaluation.scalar_upper
#print Bolza.WPNativeBolzaEvaluation.U_B
#print axioms Bolza.WPNativeBolzaEvaluation.U_B
#print Bolza.WPNativeBolzaEvaluation.S_B
#print axioms Bolza.WPNativeBolzaEvaluation.S_B
#print Bolza.WPNativeBolzaEvaluation.c1_systole_lower
#print axioms Bolza.WPNativeBolzaEvaluation.c1_systole_lower
#print Bolza.WPNativeBolzaEvaluation.normedGroup
#print axioms Bolza.WPNativeBolzaEvaluation.normedGroup
#print Bolza.WPNativeBolzaEvaluation.normedSpace
#print axioms Bolza.WPNativeBolzaEvaluation.normedSpace
#print Bolza.WPNativeBolzaEvaluation.native_area
#print axioms Bolza.WPNativeBolzaEvaluation.native_area
#print Bolza.WPNativeBolzaEvaluation.native_norm
#print axioms Bolza.WPNativeBolzaEvaluation.native_norm
#print Bolza.WPNativeBolzaEvaluation.native_sup_bound
#print axioms Bolza.WPNativeBolzaEvaluation.native_sup_bound
#print Bolza.WPNativeBolzaEvaluation.evaluationConstant_sq_upper
#print axioms Bolza.WPNativeBolzaEvaluation.evaluationConstant_sq_upper
#print Bolza.WPNativeBolzaEvaluation.F003
#print axioms Bolza.WPNativeBolzaEvaluation.F003
#print Bolza.WPNativeBolzaEvaluation.Geometry
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry
#print Bolza.WPNativeBolzaEvaluation.Geometry.mk
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.mk
#print Bolza.WPNativeBolzaEvaluation.Geometry.rho
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.rho
#print Bolza.WPNativeBolzaEvaluation.Geometry.compatible
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.compatible
#print Bolza.WPNativeBolzaEvaluation.Geometry.positive
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.positive
#print Bolza.WPNativeBolzaEvaluation.Geometry.measurable
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.measurable
#print Bolza.WPNativeBolzaEvaluation.Geometry.metric
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.metric
#print Bolza.WPNativeBolzaEvaluation.Geometry.assembled
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.assembled
#print Bolza.WPNativeBolzaEvaluation.Geometry.group
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.group
#print Bolza.WPNativeBolzaEvaluation.Geometry.disjoint
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.disjoint
#print Bolza.WPNativeBolzaEvaluation.Geometry.analytic
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.analytic
#print Bolza.WPNativeBolzaEvaluation.Geometry.projection
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.projection
#print Bolza.WPNativeBolzaEvaluation.Geometry.quotient
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.quotient
#print Bolza.WPNativeBolzaEvaluation.Geometry.projection_eq
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.projection_eq
#print Bolza.WPNativeBolzaEvaluation.Geometry.localDiffeo
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.localDiffeo
#print Bolza.WPNativeBolzaEvaluation.Geometry.pullback
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.pullback
#print Bolza.WPNativeBolzaEvaluation.Geometry.signBase
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.signBase
#print Bolza.WPNativeBolzaEvaluation.Geometry.signPositive
#print axioms Bolza.WPNativeBolzaEvaluation.Geometry.signPositive

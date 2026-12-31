/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeGeneratorActionBase
public import Bolza.T3NativeWPReflection

/-! H1 action of the actual antiholomorphic curve reflection.

On the SAME G, native volume `metricVolume G.group G.disjoint G.quotient`, full actual H1,
D0n and M0n (the context of `T3NativeGeneratorAction`):

* `reflection_measurePreserving`: the reflection preserves the native volume
  (`ThinPartSourceSymmetry.measurePreserving` with the derived metric law).
* `reflection_action`: there is a linear map R on the full H1 space with
  `value (R u) =ᵐ value u ∘ GlobalReflection.homeomorph`, D0n and M0n invariance,
  surjectivity and `R (R u) = u` (the reflection is an involution, `GlobalReflection.square`).

The regularity (`T3NativeWPReflection.realDiffeomorph`), the metric law
(`T3NativeWPReflection.metric`) and the volume law are derived from the native hyperbolic
lift of the reflection; no isometry, measure or regularity premise is supplied.

Not proved here: the cell/raw covector law of the reflection (the chart derivative is
conjugate linear, `anti = true`), its `FormPullback.Change`, the Beltrami action on `ν n`
and `I • ν n`, the antipodal composite, character laws, the character frame instance, the
splitting identity, family, WP coverage, radius or local maximality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeReflectionAction
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- The native volume is preserved by the actual reflection (derived metric law). -/
theorem reflection_measurePreserving :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    MeasurePreserving (GlobalReflection.homeomorph : Space → Space) μN μN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  exact ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (T3NativeWPReflection.realDiffeomorph G)
    (fun p v w => T3NativeWPReflection.metric G p v w)

/-- The H1 action of the actual reflection: pullback value law, D0n/M0n invariance,
surjectivity and involution on the full actual H1 space. -/
theorem reflection_action :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ R : H0 →ₗ[ℝ] H0,
      (∀ u, ((sv (R u) : Lp ℝ 2 μN) : Space → ℝ) =ᵐ[μN]
        fun p => (sv u : Space → ℝ) (GlobalReflection.homeomorph p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      Function.Surjective R ∧ (∀ u, R (R u) = u) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  have hφ : ContMDiff P P ∞ (GlobalReflection.homeomorph : Space → Space) :=
    (T3NativeWPReflection.realDiffeomorph G).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (GlobalReflection.homeomorph.symm : Space → Space) :=
    (T3NativeWPReflection.realDiffeomorph G).symm.contMDiff.of_le le_top
  have hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (GlobalReflection.homeomorph p)) _
        (mfderiv P P GlobalReflection.homeomorph p v)
        (mfderiv P P GlobalReflection.homeomorph p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPReflection.metric G p v w
  have hmp : MeasurePreserving (GlobalReflection.homeomorph : Space → Space) μN μN :=
    reflection_measurePreserving G
  have hinv : ∀ p, GlobalReflection.homeomorph (GlobalReflection.homeomorph p) = p :=
    fun p => GlobalReflection.square p
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp
      hiso u]
    exact Lp.coeFn_compMeasurePreserving (sv u) hmp
  · exact LocalMaximalitySourceIsometryH1.action_energy G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_mass G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_surjective G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
      GlobalReflection.homeomorph hφ hφs hmp hiso hinv
  · exact LocalMaximalitySourceIsometryH1.action_right_inverse G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A GlobalReflection.homeomorph hφ hφs hmp hiso
      GlobalReflection.homeomorph hφ hφs hmp hiso hinv

end Bolza.T3NativeReflectionAction

run_cmd do
  for n in [
    ``Bolza.T3NativeReflectionAction.reflection_measurePreserving,
    ``Bolza.T3NativeReflectionAction.reflection_action] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeReflectionAction.reflection_measurePreserving
#print axioms Bolza.T3NativeReflectionAction.reflection_action

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorChartTransport
public import Bolza.T3NativeGeneratorActionBase

/-! The density law `Generator.DensityInvariant` for the actual metric densities.

`GeneratorChartTransport.coefficient_law` assumed
`g.DensityInvariant rho`. Here it is derived for the SAME actual geometry G.

* `bridge` (generic): for a map differentiable in both model structures,
  `tangentEquiv (f p) (dᴾf u) = dᶜf (tangentEquiv p u)` (chain rule through the identity
  map between the real-plane and complex models).
* `complex_isometry` (generic): an isometry of the pulled bundle `bundle (gC := gC)` for
  `mfderiv P P` is an isometry of gC for `mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)`.
* `generator_mdiff_all`: every actual generator is `𝓘(ℝ,ℂ)`-differentiable everywhere.
* `generator_complex_isometry`: from `T3NativeWPGenerators.metric` (derived, not assumed).
* `density_invariant`: `G.rho i k p = G.rho i' l (g p) · ‖deriv (g.coordinate i j k l) w‖²`,
  from `rho_unit` (density = squared length of the chart unit vector), the isometry,
  `generator_transport` and the target chart metric.
* `coefficient_law_actual`: `coefficient_law` for `G.rho` with no density hypothesis.

Not in this file: the change to `MeasurableFrame.Cover` cell charts, the P/Ic bridge inside `raw`, and
the a.e. `FormPullback.Change` assembly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.GeneratorDensityInvariant
open Complex Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas GeneratorTransport ChartTransport GeneratorChartTransport
open LocalMaximalityModelMetric

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)

section Generic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]

/-- The two model derivatives of the same map agree through `tangentEquiv`. -/
theorem bridge (f : M → M) (p : M) (hC : MDifferentiableAt C C f p)
    (hP : letI := ThinPartRealModel.chartedSpace M
      MDifferentiableAt P P f p)
    (u : letI := ThinPartRealModel.chartedSpace M
      TangentSpace P p) :
    letI := ThinPartRealModel.chartedSpace M
    tangentEquiv (f p) (mfderiv P P f p u) = mfderiv C C f p (tangentEquiv p u) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hid : ∀ x : M, MDifferentiableAt P C (fun x : M => x) x := fun x =>
    ThinPartRealModel.identity_to_complex.mdifferentiable (by simp) x
  have h1 : mfderiv P C ((fun x : M => x) ∘ f) p =
      (mfderiv P C (fun x : M => x) (f p)).comp (mfderiv P P f p) :=
    mfderiv_comp p (hid (f p)) hP
  have h2 : mfderiv P C (f ∘ (fun x : M => x)) p =
      (mfderiv C C f p).comp (mfderiv P C (fun x : M => x) p) :=
    mfderiv_comp p hC (hid p)
  have hc := congrArg (fun L => L u) (h1.symm.trans h2)
  have e1 : ∀ (x : M) (v : TangentSpace P x),
      tangentEquiv x v = mfderiv P C (fun x : M => x) x v := fun x v =>
    congrArg (fun L => L v) (tangentEquiv_coe x)
  calc tangentEquiv (f p) (mfderiv P P f p u)
      = mfderiv P C (fun x : M => x) (f p) (mfderiv P P f p u) := e1 _ _
    _ = mfderiv C C f p (mfderiv P C (fun x : M => x) p u) := hc
    _ = mfderiv C C f p (tangentEquiv p u) := by rw [e1 p u]

variable [gC : RiemannianBundle (fun p : M => TangentSpace C p)]

/-- An isometry of the pulled real-plane bundle is an isometry of gC in the complex model. -/
theorem complex_isometry (f : M → M) (p : M) (hC : MDifferentiableAt C C f p)
    (hP : letI := ThinPartRealModel.chartedSpace M
      MDifferentiableAt P P f p)
    (hiso : letI := ThinPartRealModel.chartedSpace M
      letI := bundle (gC := gC)
      ∀ u w : TangentSpace P p,
        inner ℝ (mfderiv P P f p u) (mfderiv P P f p w) = inner ℝ u w)
    (v w : TangentSpace C p) :
    gC.g.inner (f p) (mfderiv C C f p v) (mfderiv C C f p w) = gC.g.inner p v w := by
  letI := ThinPartRealModel.chartedSpace M
  letI := bundle (gC := gC)
  have h := hiso ((tangentEquiv p).symm v) ((tangentEquiv p).symm w)
  have h1 := inner_eq (gC := gC) (f p) (mfderiv P P f p ((tangentEquiv p).symm v))
    (mfderiv P P f p ((tangentEquiv p).symm w))
  have h2 := inner_eq (gC := gC) p ((tangentEquiv p).symm v) ((tangentEquiv p).symm w)
  have hh := h1.symm.trans (h.trans h2)
  rw [bridge f p hC hP, bridge f p hC hP] at hh
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh

end Generic

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- Every actual generator is `𝓘(ℝ,ℂ)`-differentiable at every point. -/
theorem generator_mdiff_all (g : Generator) (p : Space) :
    MDifferentiableAt C C g.homeomorph p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hw : chart i k p ∈ parameters k := by
    have h := (chart i k).map_source hp
    rwa [chart_target] at h
  obtain ⟨j, l, hd⟩ := g.cover i k (chart i k p) hw
  have h := generator_mdiff g i j k l (chart i k p) hd
  rwa [(chart i k).left_inv hp] at h

variable (G : WPNativeBolzaEvaluation.Geometry)

include G in
theorem generator_real_mdiff (g : Generator) (p : Space) :
    MDifferentiableAt P P g.homeomorph p :=
  (T3NativeGeneratorAction.realGenerator G g).contMDiff.mdifferentiable (by simp) p

/-- The actual generators are isometries of `G.metric` in the complex model. -/
theorem generator_complex_isometry (g : Generator) (p : Space) (v w : TangentSpace C p) :
    G.metric.g.inner (g.homeomorph p) (mfderiv C C g.homeomorph p v)
      (mfderiv C C g.homeomorph p w) = G.metric.g.inner p v w :=
  complex_isometry (gC := G.metric) g.homeomorph p (generator_mdiff_all g p)
    (generator_real_mdiff G g p) (T3NativeWPGenerators.metric G g p) v w

/-- The density law for the actual densities, derived from the metric isometry. -/
theorem density_invariant (g : Generator) : g.DensityInvariant G.rho := by
  intro i j k l w hw
  have hp : (chart i k).symm w ∈ (chart i k).source :=
    (chart i k).map_target (target_mem g i j k l w hw)
  have hgp := image_mem g i j k l w hw
  have hs : QuadraticGram.parameterPoint i k w (g.source_target i j k l w hw).1 =
      ⟨(chart i k).symm w, hp⟩ := Subtype.ext rfl
  have ht : QuadraticGram.parameterPoint (g.targetSide i j) l (g.coordinate i j k l w)
        (g.source_target i j k l w hw).2.1 =
      ⟨g.homeomorph ((chart i k).symm w), hgp⟩ :=
    Subtype.ext (g.source_target i j k l w hw).2.2
  rw [hs, ht]
  have h1 := LocalMaximalityCurveCoefficient.rho_unit (g0 := G.metric)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled i k ⟨(chart i k).symm w, hp⟩
  have h2 := generator_complex_isometry G g ((chart i k).symm w)
    (LocalConformalFrame.frame i k ((chart i k).symm w) hp 1 0)
    (LocalConformalFrame.frame i k ((chart i k).symm w) hp 1 0)
  have h3 := G.assembled (g.homeomorph ((chart i k).symm w))
    (mfderiv C C g.homeomorph ((chart i k).symm w)
      (LocalConformalFrame.frame i k ((chart i k).symm w) hp 1 0))
    (mfderiv C C g.homeomorph ((chart i k).symm w)
      (LocalConformalFrame.frame i k ((chart i k).symm w) hp 1 0))
  rw [FrameChange.assembledMetric_in_chart _ _ G.compatible (g.targetSide i j) l _ hgp,
    LocalConformalFrame.metric_apply] at h3
  have hc : LocalConformalFrame.coordinates (g.targetSide i j) l
      (g.homeomorph ((chart i k).symm w)) hgp
      (mfderiv C C g.homeomorph ((chart i k).symm w)
        (LocalConformalFrame.frame i k ((chart i k).symm w) hp 1 0)) =
      deriv (g.coordinate i j k l) w := by
    rw [coordinates_eq, generator_transport g i j k l w hw,
      ← coordinates_eq i k ((chart i k).symm w) hp, LocalConformalFrame.coordinates_frame]
    simp [Complex.coe_orthonormalBasisOneI]
  rw [hc, real_inner_self_eq_norm_sq] at h3
  rw [h1, ← h2, h3]

/-- `coefficient_law` for the actual densities, with no density hypothesis. -/
theorem coefficient_law_actual (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) (v : TangentSpace C ((chart i k).symm w)) :
    LocalMaximalityCurveCoefficient.localCoefficient G.rho i k ((chart i k).symm w)
        ((chart i k).map_target (target_mem g i j k l w hw)) v =
      LocalMaximalityCurveCoefficient.localCoefficient G.rho (g.targetSide i j) l
          (g.homeomorph ((chart i k).symm w)) (image_mem g i j k l w hw)
          (mfderiv C C g.homeomorph ((chart i k).symm w) v) *
        pullPhase (deriv (g.coordinate i j k l) w) :=
  coefficient_law G.rho G.positive g (density_invariant G g) i j k l w hw v

end Bolza.GeneratorDensityInvariant

run_cmd do
  for n in [``Bolza.GeneratorDensityInvariant.bridge,
      ``Bolza.GeneratorDensityInvariant.complex_isometry,
      ``Bolza.GeneratorDensityInvariant.generator_mdiff_all,
      ``Bolza.GeneratorDensityInvariant.generator_complex_isometry,
      ``Bolza.GeneratorDensityInvariant.density_invariant,
      ``Bolza.GeneratorDensityInvariant.coefficient_law_actual] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GeneratorDensityInvariant.bridge
#print axioms Bolza.GeneratorDensityInvariant.complex_isometry
#print axioms Bolza.GeneratorDensityInvariant.generator_mdiff_all
#print axioms Bolza.GeneratorDensityInvariant.generator_complex_isometry
#print axioms Bolza.GeneratorDensityInvariant.density_invariant
#print axioms Bolza.GeneratorDensityInvariant.coefficient_law_actual

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiWeakGraph
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiWeakGradient
open Topology MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal InnerProductSpace
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent ThinPartFermiWeakTests ThinPartFermiWeakGraph
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable (ell : ℝ) [NeZero ell]

/-- Local finiteness is derived from the actual continuous Fermi density and homeomorphism. -/
theorem metricVolume_locallyFinite (hell : 0 < ell) :
    IsLocallyFiniteMeasure (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := hausdorff ell (NeZero.ne ell)
  letI := second_countable ell (NeZero.ne ell)
  letI : IsLocallyFiniteMeasure (ThinPartCollarCylinder.area ell) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (ThinPartCollarCylinder.jacobian_continuous ell)
  letI : LocallyCompactSpace (Space ell) := ChartedSpace.locallyCompactSpace Plane (Space ell)
  let H := cylinderHomeomorph ell (NeZero.ne ell)
  have hm := (cylinderHomeomorph_measurePreserving ell hell).symm H.toMeasurableEquiv
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell, ← hm.map_eq]
  haveI := Measure.IsFiniteMeasureOnCompacts.map (ThinPartCollarCylinder.area ell) H.symm
  change IsLocallyFiniteMeasure (Measure.map H.symm (ThinPartCollarCylinder.area ell))
  exact MeasureTheory.isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- Every actual L2 scalar slot is locally integrable for the constructed metric volume. -/
theorem scalar_locallyIntegrable (hell : 0 < ell) (u : Scalar ell) :
    LocallyIntegrable u (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := metricVolume_locallyFinite ell hell
  exact (Lp.memLp u).locallyIntegrable (by norm_num)

/-- Compact smooth scalar tests produce actual radial manifold tangent tests. -/
def radialTest (g : Space ell → ℝ) (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g) :
    TestField ell where
  field := field ell (fun q => (g q,0))
  regular := field_C1 ell _ ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).prodMk_space contMDiff_const)
  compact := by
    have he : components ell (field ell (fun q => (g q,0))) = fun q => (g q,0) :=
      funext (field_coordinates ell _)
    rw [he]
    exact hc.comp_left (g := fun r : ℝ => (r,(0:ℝ))) rfl

theorem radialTest_components (g : Space ell → ℝ) (hg : ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) (q : Space ell) :
    components ell (radialTest ell g hg hc).field q = (g q,0) := by
  change globalCoordinates ell q (field ell (fun z => (g z,0)) q) = _
  exact field_coordinates ell (fun z => (g z,0)) q

/-- Reciprocal metric scale is smooth everywhere; ell is nonzero and cosh is positive. -/
theorem reciprocalScale_C1 :
    ContMDiff P IR 1 (fun q : Space ell => (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) := by
  have h : ContDiff ℝ 1 (fun r : ℝ => (ell*Real.cosh r)⁻¹) :=
    (contDiff_const.mul Real.contDiff_cosh).inv (fun r => mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos r)))
  exact h.contMDiff.comp ((ThinPartFermiRiemannian.radius_analytic ell).of_le (by simp))

/-- Compact smooth scalars also give normalized angular tangent tests, with load exactly g. -/
def angularTest (g : Space ell → ℝ) (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g) :
    TestField ell where
  field := field ell (fun q => (0,g q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹))
  regular := field_C1 ell _ (contMDiff_const.prodMk_space ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mul (reciprocalScale_C1 ell)))
  compact := by
    have he : components ell (field ell (fun q => (0,g q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹))) =
        fun q => (0,g q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) :=
      funext (field_coordinates ell _)
    rw [he]
    exact (hc.mul_right).comp_left (g := fun r : ℝ => ((0:ℝ),r)) rfl

theorem angularTest_components (g : Space ell → ℝ) (hg : ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) (q : Space ell) :
    components ell (angularTest ell g hg hc).field q =
      (0,g q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) := by
  change globalCoordinates ell q (field ell (fun z => (0,g z*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell z))⁻¹)) q) = _
  exact field_coordinates ell (fun z => (0,g z*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell z))⁻¹)) q

theorem radialTest_loads (g : Space ell → ℝ) (hg : ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) :
    radial ell (radialTest ell g hg hc) = g ∧ angular ell (radialTest ell g hg hc) = 0 := by
  constructor <;> funext q <;> simp [radial,angular,radialTest_components]

theorem angularTest_loads (g : Space ell → ℝ) (hg : ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) :
    radial ell (angularTest ell g hg hc) = 0 ∧ angular ell (angularTest ell g hg hc) = g := by
  have hn : ∀ q : Space ell, ell*Real.cosh (ThinPartFermiRiemannian.radius ell q) ≠ 0 :=
    fun q => mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos _))
  constructor
  · funext q; simp [radial,angularTest_components]
  · funext q
    change (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*
      (components ell (angularTest ell g hg hc).field q).2 = g q
    rw [angularTest_components]
    field_simp [NeZero.ne ell]

/-- L2 scalar tests separate actual L2 fields on this manifold, by the pinned distribution lemma. -/
theorem scalar_eq_zero_of_pairings (hell : 0 < ell) (u : Scalar ell)
    (h : ∀ g : Space ell → ℝ, ContMDiff P IR ∞ g → HasCompactSupport g →
      (∫ q, g q*u q ∂ThinPartFermiMetricVolume.metricVolume ell) = 0) : u = 0 := by
  letI := hausdorff ell (NeZero.ne ell)
  letI := second_countable ell (NeZero.ne ell)
  letI : SigmaCompactSpace (Space ell) := (cylinderHomeomorph ell (NeZero.ne ell)).isClosedEmbedding.sigmaCompactSpace
  have hz := ae_eq_zero_of_integral_contMDiff_smul_eq_zero P (scalar_locallyIntegrable ell hell u) h
  exact Lp.eq_zero_iff_ae_eq_zero.mpr hz

theorem real_toLp_pair (hell : 0 < ell) (g : Space ell → ℝ)
    (hg : MemLp g 2 (ThinPartFermiMetricVolume.metricVolume ell)) (u : Scalar ell) :
    inner ℝ (hg.toLp g) u = ∫ q, g q*u q ∂ThinPartFermiMetricVolume.metricVolume ell := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with q hq
  rw [hq]
  simp [mul_comm]

theorem state_eta (s : State ell) : assemble ell (s 0) (s 1) (s 2) = s := by
  ext i
  fin_cases i <;> rfl

/-- Zero scalar value forces both weak-gradient slots to vanish; no separation hypothesis is assumed. -/
theorem gradient_unique_zero (hell : 0 < ell) (s : State ell)
    (hs : s ∈ weakGraph ell hell) (hu : s 0 = 0) : s = 0 := by
  have hr : s 1 = 0 := by
    apply scalar_eq_zero_of_pairings ell hell
    intro g hg hc
    let X := radialTest ell g hg hc
    have h := hs X
    change inner ℝ (testState ell hell X) s = 0 at h
    rw [← state_eta ell s,testState,assemble_inner,hu,inner_zero_right] at h
    have ha : (angular_memLp ell hell X).toLp (angular ell X) = 0 := by
      have hz := (radialTest_loads ell g hg hc).2
      simp only [X,hz,MemLp.toLp_zero]
    rw [ha,inner_zero_left,add_zero,zero_add,real_toLp_pair ell hell] at h
    simpa only [X,(radialTest_loads ell g hg hc).1] using h
  have ha : s 2 = 0 := by
    apply scalar_eq_zero_of_pairings ell hell
    intro g hg hc
    let X := angularTest ell g hg hc
    have h := hs X
    change inner ℝ (testState ell hell X) s = 0 at h
    rw [← state_eta ell s,testState,assemble_inner,hu,hr,inner_zero_right,inner_zero_right,
      zero_add,zero_add,real_toLp_pair ell hell] at h
    simpa only [X,(angularTest_loads ell g hg hc).2] using h
  rw [← state_eta ell s,hu,hr,ha]
  ext i
  fin_cases i <;> simp [assemble]

/-- The complete graph is an actual single-valued weak-gradient graph over scalar L2. -/
theorem value_injective (hell : 0 < ell) :
    Function.Injective (fun s : weakGraph ell hell => (s : State ell) 0) := by
  intro s t h
  have hz : ((s-t : weakGraph ell hell) : State ell) = 0 :=
    gradient_unique_zero ell hell _ (s-t).property (by change (s:State ell) 0-(t:State ell) 0 = 0; exact sub_eq_zero.mpr h)
  apply sub_eq_zero.mp
  exact Subtype.ext hz

/-- The scalar value map from the complete weak graph has operator norm at most one. -/
def valueMap (hell : 0 < ell) : weakGraph ell hell →L[ℝ] Scalar ell :=
  (PiLp.proj 2 (fun _ : Fin 3 => Scalar ell) 0).comp (weakGraph ell hell).subtypeL

theorem valueMap_apply (hell : 0 < ell) (s : weakGraph ell hell) : valueMap ell hell s = (s : State ell) 0 := rfl

theorem valueMap_bound (hell : 0 < ell) (s : weakGraph ell hell) : ‖valueMap ell hell s‖ ≤ ‖s‖ :=
  PiLp.norm_apply_le (s : State ell) 0

/-- The scalar H1 domain is exactly the range of the now-proved injective value map.
Its complete Hilbert realization is the weak graph, with its value-plus-gradient norm. -/
def scalarDomain (hell : 0 < ell) : Submodule ℝ (Scalar ell) := (valueMap ell hell).toLinearMap.range

def scalarEquiv (hell : 0 < ell) : weakGraph ell hell ≃ₗ[ℝ] scalarDomain ell hell :=
  LinearEquiv.ofInjective (valueMap ell hell).toLinearMap (value_injective ell hell)

theorem scalarEquiv_value (hell : 0 < ell) (s : weakGraph ell hell) :
    (scalarEquiv ell hell s : Scalar ell) = (s : State ell) 0 := rfl

theorem scalarDomain_mem (hell : 0 < ell) (u : Scalar ell) :
    u ∈ scalarDomain ell hell ↔ ∃ r a : Scalar ell, assemble ell u r a ∈ weakGraph ell hell := by
  constructor
  · rintro ⟨s,hs⟩
    change (s : State ell) 0 = u at hs
    refine ⟨(s : State ell) 1,(s : State ell) 2,?_⟩
    rw [← hs,state_eta]
    exact s.property
  · rintro ⟨r,a,h⟩
    exact ⟨⟨assemble ell u r a,h⟩,rfl⟩

/-- Uniqueness is for both normalized gradient L2 classes, not just the chosen trial. -/
theorem scalarDomain_unique (hell : 0 < ell) (u r a r' a' : Scalar ell)
    (h : assemble ell u r a ∈ weakGraph ell hell) (h' : assemble ell u r' a' ∈ weakGraph ell hell) :
    r = r' ∧ a = a' := by
  have he : (⟨assemble ell u r a,h⟩ : weakGraph ell hell) = ⟨assemble ell u r' a',h'⟩ :=
    value_injective ell hell rfl
  exact ⟨congrArg (fun s : weakGraph ell hell => (s : State ell) 1) he,
    congrArg (fun s : weakGraph ell hell => (s : State ell) 2) he⟩

/-- The general reconstructed tangent bundle map is continuous in basepoint and coordinates. -/
def tangentRealization (p : Space ell × Plane) : TangentBundle P (Space ell) :=
  ⟨p.1,field ell (fun _ => p.2) p.1⟩

theorem tangentRealization_continuous : Continuous (tangentRealization ell) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt,?_⟩
  apply continuous_snd.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((chartAt Plane p.1).open_source.mem_nhds (mem_chart_source Plane p.1))] with z hz
  change (trivializationAt Plane (TangentSpace P : Space ell → Type) p.1
    ⟨z.1,field ell (fun _ => z.2) z.1⟩).2 = z.2
  rw [components_trivialization ell (field ell (fun _ => z.2)) p.1 z.1 hz]
  exact field_coordinates ell _ z.1

/-- Selected representatives of arbitrary normalized L2 slots give an actual tangent field. -/
def gradientField (s : State ell) (q : Space ell) : TangentSpace P q :=
  field ell (fun z => ((s 1) z,(s 2) z*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell z))⁻¹)) q

theorem gradientField_measurable (s : State ell) :
    @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
      (fun q => (⟨q,gradientField ell s q⟩ : TangentBundle P (Space ell))) := by
  letI : MeasurableSpace (TangentBundle P (Space ell)) := borel _
  letI : BorelSpace (TangentBundle P (Space ell)) := ⟨rfl⟩
  have hr : Measurable (fun q => (s 1) q) := (Lp.stronglyMeasurable (s 1)).measurable
  have ha : Measurable (fun q => (s 2) q) := (Lp.stronglyMeasurable (s 2)).measurable
  have hc := (reciprocalScale_C1 ell).continuous.measurable
  exact (tangentRealization_continuous ell).measurable.comp
    (measurable_id.prodMk (hr.prodMk (ha.mul hc)))

open scoped Bundle in
theorem gradientField_norm_sq (s : State ell) (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖gradientField ell s q‖^2 = (s 1 q)^2+(s 2 q)^2 := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [← real_inner_self_eq_norm_sq,ThinPartFermiRiemannian.installed_inner]
  unfold gradientField
  rw [field_metric]
  unfold ThinPartCollarCylinder.metric
  have hn := mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos (ThinPartFermiRiemannian.radius ell q)))
  change s 1 q*s 1 q+(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))^2*
    (s 2 q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹)*
    (s 2 q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) = _
  field_simp [NeZero.ne ell]
  <;> ring

open scoped Bundle in
theorem gradientField_pairing (s : State ell) (X : TestField ell) (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    inner ℝ (gradientField ell s q) (X.field q) = s 1 q*radial ell X q+s 2 q*angular ell X q := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [ThinPartFermiRiemannian.installed_inner]
  unfold fiberMetric gradientField
  rw [field_coordinates]
  unfold ThinPartCollarCylinder.metric
  have hn := mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos (ThinPartFermiRiemannian.radius ell q)))
  change s 1 q*(components ell X.field q).1+(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))^2*
    (s 2 q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹)*(components ell X.field q).2 = _
  unfold radial angular
  field_simp [NeZero.ne ell]
  <;> ring

open scoped Bundle in
theorem gradientField_energy (s : State ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Integrable (fun q => ‖gradientField ell s q‖^2) (ThinPartFermiMetricVolume.metricVolume ell) ∧
    (∫ q, ‖gradientField ell s q‖^2 ∂ThinPartFermiMetricVolume.metricVolume ell) = ‖s 1‖^2+‖s 2‖^2 := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have hr := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (s 1))).mp (Lp.memLp (s 1))
  have ha := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (s 2))).mp (Lp.memLp (s 2))
  simp_rw [gradientField_norm_sq]
  refine ⟨hr.add ha,?_⟩
  rw [integral_add hr ha]
  have nr := real_toLp_norm_sq ell (s 1) (Lp.memLp (s 1))
  have na := real_toLp_norm_sq ell (s 2) (Lp.memLp (s 2))
  simpa only [Lp.toLp_coeFn] using congrArg₂ (·+·) nr.symm na.symm

open scoped Bundle in
/-- The original complete-graph norm is exactly scalar L2 mass plus actual tangent energy. -/
theorem graph_norm_energy (hell : 0 < ell) (s : weakGraph ell hell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖s‖^2 = ‖valueMap ell hell s‖^2+
      ∫ q, ‖gradientField ell (s : State ell) q‖^2 ∂ThinPartFermiMetricVolume.metricVolume ell := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [(gradientField_energy ell (s : State ell)).2,valueMap_apply]
  change ‖(s : State ell)‖^2 = _
  conv_lhs => rw [← state_eta ell (s : State ell),assemble_norm_sq]
  ring

open scoped Bundle in
theorem gradientField_pairing_integrable (hell : 0 < ell) (s : State ell) (X : TestField ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Integrable (fun q => inner ℝ (gradientField ell s q) (X.field q)) (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  simp_rw [gradientField_pairing]
  exact ((Lp.memLp (s 1)).integrable_mul (radial_memLp ell hell X)).add
    ((Lp.memLp (s 2)).integrable_mul (angular_memLp ell hell X))

open scoped Bundle in
/-- The checked graph constraints are exactly the actual manifold distributional identity. -/
theorem weakFunctional_integral (hell : 0 < ell) (s : State ell) (X : TestField ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    weakFunctional ell hell X s =
      (∫ q, s 0 q*divergence ell X.field q ∂ThinPartFermiMetricVolume.metricVolume ell)+
      (∫ q, inner ℝ (gradientField ell s q) (X.field q) ∂ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  change inner ℝ (testState ell hell X) s = _
  conv_lhs => rw [← state_eta ell s,testState,assemble_inner]
  rw [real_toLp_pair ell hell,real_toLp_pair ell hell,real_toLp_pair ell hell]
  simp_rw [gradientField_pairing]
  have hi1 : Integrable (fun q => s 1 q*radial ell X q) (ThinPartFermiMetricVolume.metricVolume ell) :=
    (Lp.memLp (s 1)).integrable_mul (radial_memLp ell hell X)
  have hi2 : Integrable (fun q => s 2 q*angular ell X q) (ThinPartFermiMetricVolume.metricVolume ell) :=
    (Lp.memLp (s 2)).integrable_mul (angular_memLp ell hell X)
  rw [integral_add hi1 hi2]
  have h (f g : Space ell → ℝ) :
      (∫ q, f q*g q ∂ThinPartFermiMetricVolume.metricVolume ell) =
        ∫ q, g q*f q ∂ThinPartFermiMetricVolume.metricVolume ell := by
    congr 1; funext q; ring
  rw [h (divergence ell X.field),h (radial ell X),h (angular ell X)]
  ring

open scoped Bundle in
theorem weakGraph_iff_manifold (hell : 0 < ell) (s : State ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    s ∈ weakGraph ell hell ↔ ∀ X : TestField ell,
      (∫ q, s 0 q*divergence ell X.field q ∂ThinPartFermiMetricVolume.metricVolume ell) =
        -(∫ q, inner ℝ (gradientField ell s q) (X.field q) ∂ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [weakGraph_mem]
  simp_rw [weakFunctional_integral,eq_neg_iff_add_eq_zero]

/-- The literal trial is in the scalar H1 domain, with the gradient already verified geometrically. -/
theorem trial_scalarDomain (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    valueL2 ell hell w ∈ scalarDomain ell hell :=
  ⟨trialElement ell hell w hw,rfl⟩

/-- A scalar-domain type synonym gives H1 its graph topology without overriding L2 instances. -/
def ScalarH1 (hell : 0 < ell) : Type := ↥(scalarDomain ell hell)

def scalarH1AddCommGroup (hell : 0 < ell) : AddCommGroup (ScalarH1 ell hell) :=
  inferInstanceAs (AddCommGroup (scalarDomain ell hell))
attribute [instance] scalarH1AddCommGroup

def scalarH1Module (hell : 0 < ell) : Module ℝ (ScalarH1 ell hell) :=
  inferInstanceAs (Module ℝ (scalarDomain ell hell))
attribute [instance] scalarH1Module

def scalarH1Equiv (hell : 0 < ell) : weakGraph ell hell ≃ₗ[ℝ] ScalarH1 ell hell :=
  scalarEquiv ell hell

/-- Transport the graph norm to the literal scalar domain; this is not its inherited L2 norm. -/
def scalarNormedGroup (hell : 0 < ell) : NormedAddCommGroup (ScalarH1 ell hell) :=
  NormedAddCommGroup.induced _ _ (scalarH1Equiv ell hell).symm (scalarH1Equiv ell hell).symm.injective

def scalarNormedSpace (hell : 0 < ell) :
    letI := scalarNormedGroup ell hell
    NormedSpace ℝ (ScalarH1 ell hell) := by
  letI := scalarNormedGroup ell hell
  exact NormedSpace.induced ℝ _ _ (scalarH1Equiv ell hell).symm

def scalarInnerProduct (hell : 0 < ell) :
    letI := scalarNormedGroup ell hell
    InnerProductSpace ℝ (ScalarH1 ell hell) := by
  letI := scalarNormedGroup ell hell
  exact InnerProductSpace.induced (scalarH1Equiv ell hell).symm

/-- Actual scalar H1 and the complete weak graph are linearly isometric for the graph norm. -/
def scalarIsometry (hell : 0 < ell) :
    letI := scalarNormedGroup ell hell
    letI := scalarNormedSpace ell hell
    ScalarH1 ell hell ≃ₗᵢ[ℝ] weakGraph ell hell := by
  letI := scalarNormedGroup ell hell
  letI := scalarNormedSpace ell hell
  exact { (scalarH1Equiv ell hell).symm with norm_map' := fun _ => rfl }

theorem scalar_complete (hell : 0 < ell) :
    letI := scalarNormedGroup ell hell
    CompleteSpace (ScalarH1 ell hell) := by
  letI := scalarNormedGroup ell hell
  letI := scalarNormedSpace ell hell
  exact (scalarIsometry ell hell).toIsometryEquiv.completeSpace

open scoped Bundle in
/-- The scalar-domain norm is actual L2 value norm plus installed tangent-gradient energy. -/
theorem scalar_norm_energy (hell : 0 < ell) (u : ScalarH1 ell hell) :
    letI := scalarNormedGroup ell hell
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖u‖^2 = ‖((show scalarDomain ell hell from u) : Scalar ell)‖^2+
      ∫ q, ‖gradientField ell ((scalarH1Equiv ell hell).symm u : State ell) q‖^2
        ∂ThinPartFermiMetricVolume.metricVolume ell := by
  letI := scalarNormedGroup ell hell
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have hv : valueMap ell hell ((scalarH1Equiv ell hell).symm u) =
      ((show scalarDomain ell hell from u) : Scalar ell) :=
    LinearEquiv.ofInjective_symm_apply (h := value_injective ell hell) _ _
  change ‖(scalarH1Equiv ell hell).symm u‖^2 = _
  rw [graph_norm_energy,hv]

/-- Selected L2 representatives recover the previously constructed literal tangent gradient a.e. -/
theorem gradientField_trial_ae (hell : 0 < ell) (w : ℝ) :
    ∀ᵐ q ∂ThinPartFermiMetricVolume.metricVolume ell,
      gradientField ell (trialState ell hell w) q = trialGradient ell w q := by
  have hr := (ThinPartFermiWeakGraph.radialGradient_memLp ell hell w).coeFn_toLp
  have ha := Lp.coeFn_zero ℝ 2 (ThinPartFermiMetricVolume.metricVolume ell)
  filter_upwards [hr,ha] with q hq hq'
  apply (globalCoordinates ell q).injective
  unfold gradientField trialGradient
  rw [field_coordinates,field_coordinates]
  change (radialL2 ell hell w q,(0 : Scalar ell) q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) = _
  change radialL2 ell hell w q = _ at hq
  rw [hq,hq']
  simp only [Pi.zero_apply,zero_mul]

/-- Actual tangent coordinates, including the basepoint, are continuous on the full bundle. -/
def tangentCoordinates (v : TangentBundle P (Space ell)) : Space ell × Plane :=
  (v.proj,globalCoordinates ell v.proj v.2)

theorem tangentCoordinates_continuous : Continuous (tangentCoordinates ell) := by
  apply (FiberBundle.continuous_proj Plane (TangentSpace P : Space ell → Type)).prodMk
  rw [continuous_iff_continuousAt]
  intro v
  have hc := ((trivializationAt Plane (TangentSpace P : Space ell → Type) v.proj).continuousAt
    FiberBundle.mem_trivializationAt_proj_source).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj Plane (TangentSpace P : Space ell → Type)).continuousAt.preimage_mem_nhds
    ((chartAt Plane v.proj).open_source.mem_nhds (mem_chart_source Plane v.proj))] with z hz
  exact (components_trivialization ell (fun _ => (z.2 : Plane)) v.proj z.proj hz).symm

/-- Every actual measurable tangent field has measurable global coordinate components. -/
theorem field_components_measurable (X : ∀ q : Space ell, TangentSpace P q)
    (hX : @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) : Measurable (components ell X) := by
  letI : MeasurableSpace (TangentBundle P (Space ell)) := borel _
  letI : BorelSpace (TangentBundle P (Space ell)) := ⟨rfl⟩
  exact ((tangentCoordinates_continuous ell).measurable.comp hX).snd

open scoped Bundle in
theorem field_norm_sq (X : ∀ q : Space ell, TangentSpace P q) (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖X q‖^2 = (components ell X q).1^2+
      ((ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*(components ell X q).2)^2 := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [← real_inner_self_eq_norm_sq,ThinPartFermiRiemannian.installed_inner]
  unfold fiberMetric ThinPartCollarCylinder.metric components ThinPartFermiRiemannian.radius
  ring

open scoped Bundle in
/-- L2 tangent norm implies L2 of both normalized coordinates, for arbitrary measurable fields. -/
theorem field_components_memLp (X : ∀ q : Space ell, TangentSpace P q)
    (hX : @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Integrable (fun q => ‖X q‖^2) (ThinPartFermiMetricVolume.metricVolume ell) →
    MemLp (fun q => (components ell X q).1) 2 (ThinPartFermiMetricVolume.metricVolume ell) ∧
    MemLp (fun q => (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*(components ell X q).2)
      2 (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  intro hN
  have hr := (field_components_measurable ell X hX).fst
  have ha : Measurable (fun q => (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*(components ell X q).2) :=
    (measurable_const.mul ((ThinPartFermiRiemannian.radius_analytic ell).continuous.measurable.cosh)).mul
      (field_components_measurable ell X hX).snd
  constructor
  · apply (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).2
    apply hN.mono' (hr.pow_const 2).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),field_norm_sq]
    nlinarith [sq_nonneg ((ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*(components ell X q).2)]
  · apply (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2
    apply hN.mono' (ha.pow_const 2).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),field_norm_sq]
    nlinarith [sq_nonneg (components ell X q).1]

open scoped Bundle in
/-- Every measurable square-integrable actual tangent field is represented by its two L2 slots. -/
theorem exists_field_slots (X : ∀ q : Space ell, TangentSpace P q)
    (hX : @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell)))) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Integrable (fun q => ‖X q‖^2) (ThinPartFermiMetricVolume.metricVolume ell) →
    ∃ r a : Scalar ell, ∀ u : Scalar ell, ∀ᵐ q ∂ThinPartFermiMetricVolume.metricVolume ell,
      gradientField ell (assemble ell u r a) q = X q := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  intro hN
  obtain ⟨hr,ha⟩ := field_components_memLp ell X hX hN
  refine ⟨hr.toLp _,ha.toLp _,fun u => ?_⟩
  filter_upwards [hr.coeFn_toLp,ha.coeFn_toLp] with q hq hq'
  apply (globalCoordinates ell q).injective
  unfold gradientField
  rw [field_coordinates]
  change ((hr.toLp _) q,(ha.toLp _) q*(ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) = _
  rw [hq,hq']
  change ((components ell X q).1,
    (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*(components ell X q).2*
      (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))⁻¹) = components ell X q
  have hn : ell*Real.cosh (ThinPartFermiRiemannian.radius ell q) ≠ 0 :=
    mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos _))
  apply Prod.ext
  · rfl
  · dsimp
    field_simp [NeZero.ne ell]

open scoped Bundle in
/-- Exact scalar H1 characterization by arbitrary measurable L2 tangent weak gradients.
Neither direction assumes gradient admission or correctness of a chart transfer. -/
theorem scalarDomain_iff_manifold (hell : 0 < ell) (u : Scalar ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    u ∈ scalarDomain ell hell ↔
      ∃ X : ∀ q : Space ell, TangentSpace P q,
        @Measurable (Space ell) (TangentBundle P (Space ell)) inferInstance (borel _)
          (fun q => (⟨q,X q⟩ : TangentBundle P (Space ell))) ∧
        Integrable (fun q => ‖X q‖^2) (ThinPartFermiMetricVolume.metricVolume ell) ∧
        ∀ Y : TestField ell,
          Integrable (fun q => inner ℝ (X q) (Y.field q)) (ThinPartFermiMetricVolume.metricVolume ell) ∧
          (∫ q, u q*divergence ell Y.field q ∂ThinPartFermiMetricVolume.metricVolume ell) =
            -(∫ q, inner ℝ (X q) (Y.field q) ∂ThinPartFermiMetricVolume.metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  constructor
  · intro hu
    obtain ⟨r,a,hs⟩ := (scalarDomain_mem ell hell u).mp hu
    let s := assemble ell u r a
    refine ⟨gradientField ell s,gradientField_measurable ell s,(gradientField_energy ell s).1,fun Y => ?_⟩
    refine ⟨gradientField_pairing_integrable ell hell s Y,?_⟩
    exact (weakGraph_iff_manifold ell hell s).mp hs Y
  · rintro ⟨X,hX,hN,hW⟩
    obtain ⟨r,a,hra⟩ := exists_field_slots ell X hX hN
    apply (scalarDomain_mem ell hell u).mpr
    refine ⟨r,a,(weakGraph_iff_manifold ell hell _).mpr ?_⟩
    intro Y
    have he : (∫ q, inner ℝ (gradientField ell (assemble ell u r a) q) (Y.field q)
        ∂ThinPartFermiMetricVolume.metricVolume ell) =
        ∫ q, inner ℝ (X q) (Y.field q) ∂ThinPartFermiMetricVolume.metricVolume ell := by
      apply integral_congr_ae
      filter_upwards [hra u] with q hq
      rw [hq]
    change (∫ q, u q*divergence ell Y.field q ∂ThinPartFermiMetricVolume.metricVolume ell) = _
    rw [he]
    exact (hW Y).2

end Bolza.ThinPartFermiWeakGradient

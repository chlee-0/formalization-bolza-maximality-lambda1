/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiWeakTests
public import Bolza.ThinPartFermiPaths
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiWeakGraph
open Topology MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal InnerProductSpace
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent ThinPartFermiWeakTests
local notation "P" => 𝓘(ℝ, Plane)
variable (ell : ℝ) [NeZero ell]

/-- The actual compactly supported C1 tangent test class, with no assumed L2 or divergence bounds. -/
structure TestField where
  field : ∀ q : Space ell, TangentSpace P q
  regular : ContMDiff P (P).tangent 1 (fun q => (⟨q,field q⟩ : TangentBundle P (Space ell)))
  compact : HasCompactSupport (components ell field)

/-- Orthonormal, rather than coordinate, test components for the installed Fermi metric. -/
def radial (X : TestField ell) (q : Space ell) : ℝ := (components ell X.field q).1

def angular (X : TestField ell) (q : Space ell) : ℝ :=
  (ell*Real.cosh (ThinPartFermiRiemannian.radius ell q))*(components ell X.field q).2

theorem radial_continuous (X : TestField ell) : Continuous (radial ell X) :=
  (component_fst_contMDiff ell X.field X.regular).continuous

theorem angular_continuous (X : TestField ell) : Continuous (angular ell X) :=
  (continuous_const.mul (Real.continuous_cosh.comp (ThinPartFermiRiemannian.radius_analytic ell).continuous)).mul
    (component_snd_contMDiff ell X.field X.regular).continuous

theorem radial_compact (X : TestField ell) : HasCompactSupport (radial ell X) :=
  X.compact.comp_left (g := Prod.fst) rfl

theorem angular_compact (X : TestField ell) : HasCompactSupport (angular ell X) :=
  (X.compact.comp_left (g := Prod.snd) rfl).mul_left

/-- Actual divergence is zero outside the closed support of the actual section. -/
theorem divergence_support (X : TestField ell) :
    Function.support (divergence ell X.field) ⊆ tsupport (components ell X.field) := by
  intro q hq
  by_contra hn
  obtain ⟨p,rfl⟩ := ThinPartFermiPaths.parameter_surjective ell q
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    ((parameter_analytic ell).continuous.continuousAt : ContinuousAt (parameter ell) p)
  have h1 : (fun z : Plane => (components ell X.field (parameter ell z)).1*(ell*Real.cosh z.1)) =ᶠ[nhds p] 0 := by
    filter_upwards [he] with z hz
    change components ell X.field (parameter ell z) = 0 at hz
    rw [hz]
    simp
  have h2 : (fun z : Plane => (components ell X.field (parameter ell z)).2*(ell*Real.cosh z.1)) =ᶠ[nhds p] 0 := by
    filter_upwards [he] with z hz
    change components ell X.field (parameter ell z) = 0 at hz
    rw [hz]
    simp
  apply hq
  rw [divergence_lift ell X.field X.regular,h1.fderiv_eq,h2.fderiv_eq]
  simp

theorem divergence_compact (X : TestField ell) : HasCompactSupport (divergence ell X.field) :=
  X.compact.mono' (divergence_support ell X)

/-- Continuous compact support supplies actual Fermi-area L2 without finite total cylinder volume. -/
theorem cylinder_memLp (hell : 0 < ell) (f : Cylinder → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 (ThinPartCollarCylinder.area ell) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  rw [ThinPartCollarCylinder.integrable_area_iff ell hell.le]
  have hs : HasCompactSupport (fun p => f p^2) := hc.comp_left (g := fun r : ℝ => r^2) (by norm_num)
  exact ((hf.pow 2).mul (ThinPartCollarCylinder.jacobian_continuous ell)).integrable_of_hasCompactSupport hs.mul_right

theorem compact_memLp (hell : 0 < ell) (f : Space ell → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 (ThinPartFermiMetricVolume.metricVolume ell) := by
  have hC := cylinder_memLp ell hell (cylinderScalar ell f)
    (hf.comp (cylinderHomeomorph ell (NeZero.ne ell)).symm.continuous)
    (hc.comp_isClosedEmbedding (cylinderHomeomorph ell (NeZero.ne ell)).symm.isClosedEmbedding)
  have hh := hC.comp_measurePreserving (cylinderHomeomorph_measurePreserving ell hell)
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  simpa only [cylinderScalar,Function.comp_def,Homeomorph.symm_apply_apply] using hh

theorem radial_memLp (hell : 0 < ell) (X : TestField ell) :
    MemLp (radial ell X) 2 (ThinPartFermiMetricVolume.metricVolume ell) :=
  compact_memLp ell hell _ (radial_continuous ell X) (radial_compact ell X)

theorem angular_memLp (hell : 0 < ell) (X : TestField ell) :
    MemLp (angular ell X) 2 (ThinPartFermiMetricVolume.metricVolume ell) :=
  compact_memLp ell hell _ (angular_continuous ell X) (angular_compact ell X)

theorem divergence_memLp (hell : 0 < ell) (X : TestField ell) :
    MemLp (divergence ell X.field) 2 (ThinPartFermiMetricVolume.metricVolume ell) :=
  compact_memLp ell hell _ (divergence_continuous ell X.field X.regular) (divergence_compact ell X)

open scoped Bundle in
/-- The two scalar loads are the actual orthonormal components of the genuine test field. -/
theorem test_norm_sq (X : TestField ell) (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖X.field q‖^2 = radial ell X q^2+angular ell X q^2 := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [← real_inner_self_eq_norm_sq,ThinPartFermiRiemannian.installed_inner]
  unfold fiberMetric radial angular components ThinPartFermiRiemannian.radius ThinPartCollarCylinder.metric
  ring

abbrev Scalar := Lp ℝ 2 (ThinPartFermiMetricVolume.metricVolume ell)
/-- The standard Hilbert sum of actual value, radial-gradient and angular-gradient L2 classes. -/
abbrev State := PiLp 2 (fun _ : Fin 3 => Scalar ell)

def assemble (u r a : Scalar ell) : State ell := WithLp.toLp 2 ![u,r,a]

theorem assemble_apply (u r a : Scalar ell) :
    assemble ell u r a 0 = u ∧ assemble ell u r a 1 = r ∧ assemble ell u r a 2 = a := by
  constructor
  · rfl
  constructor <;> rfl

def testState (hell : 0 < ell) (X : TestField ell) : State ell :=
  assemble ell ((divergence_memLp ell hell X).toLp (divergence ell X.field))
    ((radial_memLp ell hell X).toLp (radial ell X)) ((angular_memLp ell hell X).toLp (angular ell X))

def weakFunctional (hell : 0 < ell) (X : TestField ell) : State ell →L[ℝ] ℝ :=
  innerSL ℝ (testState ell hell X)

/-- Explicit intersection of continuous distributional constraints; no correctness predicate. -/
def weakGraph (hell : 0 < ell) : ClosedSubmodule ℝ (State ell) where
  carrier := {s | ∀ X : TestField ell, weakFunctional ell hell X s = 0}
  zero_mem' := by intro X; exact map_zero _
  add_mem' := by intro s t hs ht X; rw [map_add,hs X,ht X,add_zero]
  smul_mem' := by intro c s hs X; rw [map_smul,hs X,smul_zero]
  isClosed' := by
    have hc : IsClosed (⋂ X : TestField ell, ((weakFunctional ell hell X).ker : Set (State ell))) :=
      isClosed_iInter (fun X => (weakFunctional ell hell X).isClosed_ker)
    convert hc using 1
    ext s
    simp

theorem weakGraph_mem (hell : 0 < ell) (s : State ell) :
    s ∈ weakGraph ell hell ↔ ∀ X : TestField ell, weakFunctional ell hell X s = 0 := by
  rfl

theorem weakGraph_complete (hell : 0 < ell) : CompleteSpace (weakGraph ell hell) := inferInstance

/-- The actual closed graph inherits the ambient Hilbert inner product. -/
def graphInnerProductSpace (hell : 0 < ell) : InnerProductSpace ℝ (weakGraph ell hell) := inferInstance

theorem weakGraph_closed (hell : 0 < ell) : IsClosed (weakGraph ell hell : Set (State ell)) :=
  (weakGraph ell hell).isClosed'

theorem assemble_inner (u r a v s b : Scalar ell) :
    inner ℝ (assemble ell u r a) (assemble ell v s b) =
      inner ℝ u v+inner ℝ r s+inner ℝ a b := by
  simp [PiLp.inner_apply,assemble,Fin.sum_univ_succ,add_assoc]

theorem assemble_norm_sq (u r a : Scalar ell) :
    ‖assemble ell u r a‖^2 = ‖u‖^2+‖r‖^2+‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq,assemble_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem real_toLp_inner (f g : Space ell → ℝ)
    (hf : MemLp f 2 (ThinPartFermiMetricVolume.metricVolume ell))
    (hg : MemLp g 2 (ThinPartFermiMetricVolume.metricVolume ell)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ q, f q*g q ∂ThinPartFermiMetricVolume.metricVolume ell := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with q hq hq'
  rw [hq,hq']
  simp [mul_comm]

theorem real_toLp_norm_sq (f : Space ell → ℝ)
    (hf : MemLp f 2 (ThinPartFermiMetricVolume.metricVolume ell)) :
    ‖hf.toLp f‖^2 = ∫ q, f q^2 ∂ThinPartFermiMetricVolume.metricVolume ell := by
  rw [← real_inner_self_eq_norm_sq,real_toLp_inner]
  simp only [pow_two]

def valueL2 (hell : 0 < ell) (w : ℝ) : Scalar ell :=
  (ThinPartFermiMetricVolume.trial_memLp ell w hell).toLp (trial ell (NeZero.ne ell) w)

theorem radialGradient_memLp (hell : 0 < ell) (w : ℝ) :
    MemLp (ThinPartFermiQuotient.radialGradient ell (NeZero.ne ell) w) 2 (ThinPartFermiMetricVolume.metricVolume ell) := by
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  exact ThinPartFermiQuotient.radialGradient_memLp ell hell w

def radialL2 (hell : 0 < ell) (w : ℝ) : Scalar ell :=
  (radialGradient_memLp ell hell w).toLp (ThinPartFermiQuotient.radialGradient ell (NeZero.ne ell) w)

def trialState (hell : 0 < ell) (w : ℝ) : State ell :=
  assemble ell (valueL2 ell hell w) (radialL2 ell hell w) 0

open scoped Bundle in
theorem trial_gradient_test (X : TestField ell) (w : ℝ) (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    inner ℝ (trialGradient ell w q) (X.field q) =
      ThinPartFermiQuotient.radialGradient ell (NeZero.ne ell) w q*radial ell X q := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [ThinPartFermiRiemannian.installed_inner]
  unfold fiberMetric trialGradient
  rw [field_coordinates]
  simp [ThinPartCollarCylinder.metric,radial,components]

/-- The literal zero extension is admitted by every compactly supported actual manifold test. -/
theorem trialState_mem (hell : 0 < ell) (w : ℝ) (hw : 0 < w) : trialState ell hell w ∈ weakGraph ell hell := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [weakGraph_mem]
  intro X
  change inner ℝ (testState ell hell X) (trialState ell hell w) = 0
  rw [testState,trialState,assemble_inner,inner_zero_right,add_zero]
  unfold valueL2 radialL2
  rw [real_toLp_inner,real_toLp_inner]
  have h := weak_manifold_pairing ell hell w hw X.field X.regular
  simp_rw [trial_gradient_test ell X] at h
  have hu : (∫ q, trial ell (NeZero.ne ell) w q*divergence ell X.field q ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ∫ q, divergence ell X.field q*trial ell (NeZero.ne ell) w q ∂ThinPartFermiMetricVolume.metricVolume ell := by
    congr 1; funext q; ring
  have hr : (∫ q, ThinPartFermiQuotient.radialGradient ell (NeZero.ne ell) w q*radial ell X q ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ∫ q, radial ell X q*ThinPartFermiQuotient.radialGradient ell (NeZero.ne ell) w q ∂ThinPartFermiMetricVolume.metricVolume ell := by
    congr 1; funext q; ring
  rw [hu,hr] at h
  linarith

/-- A genuine element of the proved complete weak graph, not an assumed form-domain witness. -/
def trialElement (hell : 0 < ell) (w : ℝ) (hw : 0 < w) : weakGraph ell hell :=
  ⟨trialState ell hell w,trialState_mem ell hell w hw⟩

theorem trialState_norm_sq (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    ‖trialState ell hell w‖^2 = ell*w+
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  rw [trialState,assemble_norm_sq,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
  unfold valueL2 radialL2
  rw [real_toLp_norm_sq,real_toLp_norm_sq,ThinPartFermiMetricVolume.trial_mass ell w hell hw]
  congr 1
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  exact ThinPartFermiQuotient.radial_energy ell hell w hw

/-- The admitted element has the same standard graph norm inside the complete subtype. -/
theorem trialElement_norm_sq (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    ‖trialElement ell hell w hw‖^2 = ell*w+
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) :=
  trialState_norm_sq ell hell w hw

theorem trialState_norm_upper (hell : 0 < ell) (w : ℝ) (hw : 0 < w) :
    ‖trialState ell hell w‖^2 ≤ ell*w*(3/2+Real.pi^2/(4*w^2)) := by
  rw [trialState_norm_sq ell hell w hw]
  have h := mul_le_mul_of_nonneg_left (ThinPartCollarIntegrals.energy_upper w hw) hell.le
  nlinarith

theorem trialState_ne_zero (hell : 0 < ell) (w : ℝ) (hw : 0 < w) : trialState ell hell w ≠ 0 := by
  intro hz
  have he := congrArg (fun s : State ell => s 0) hz
  change valueL2 ell hell w = 0 at he
  have hn : ‖valueL2 ell hell w‖^2 = ell*w := by
    rw [valueL2,real_toLp_norm_sq,ThinPartFermiMetricVolume.trial_mass ell w hell hw]
  rw [he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hn
  exact (ne_of_gt (mul_pos hell hw)) hn.symm

theorem trialElement_ne_zero (hell : 0 < ell) (w : ℝ) (hw : 0 < w) : trialElement ell hell w hw ≠ 0 := by
  intro hz
  exact trialState_ne_zero ell hell w hw (congrArg Subtype.val hz)

/-- Component regularity gives actual bundle-section regularity through the checked trivialization. -/
theorem field_C1 (v : Space ell → Plane) (hv : ContMDiff P P 1 v) :
    ContMDiff P (P).tangent 1 (fun q => (⟨q,field ell v q⟩ : TangentBundle P (Space ell))) := by
  intro q0
  rw [contMDiffAt_section_iff]
  apply (hv q0).congr_of_eventuallyEq
  filter_upwards [(chartAt Plane q0).open_source.mem_nhds (mem_chart_source Plane q0)] with q hq
  rw [components_trivialization ell (field ell v) q0 q hq]
  exact field_coordinates ell v q

def realBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bumpComponents (q : Space ell) : Plane :=
  (realBump (ThinPartFermiRiemannian.radius ell q),0)

theorem bumpComponents_compact : HasCompactSupport (bumpComponents ell) := by
  letI := hausdorff ell (NeZero.ne ell)
  let H := cylinderHomeomorph ell (NeZero.ne ell)
  let K : Set (Space ell) := H.symm '' (Set.Icc (-2 : ℝ) 2 ×ˢ Set.univ)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).image H.symm.continuous
  apply HasCompactSupport.intro' hK hK.isClosed
  intro q hq
  have hn : (H q).1 ∉ Set.Icc (-2 : ℝ) 2 := by
    intro hr
    exact hq ⟨H q,⟨hr,Set.mem_univ _⟩,H.symm_apply_apply q⟩
  have hb : 2 ≤ |ThinPartFermiRiemannian.radius ell q| := by
    by_contra hh
    have ha := abs_lt.mp (lt_of_not_ge hh)
    exact hn ⟨ha.1.le,ha.2.le⟩
  have hz : realBump (ThinPartFermiRiemannian.radius ell q) = 0 :=
    realBump.zero_of_le_dist (by simpa only [realBump,Real.dist_eq,sub_zero] using hb)
  simp [bumpComponents,hz]

def genuineTest : TestField ell where
  field := field ell (bumpComponents ell)
  regular := by
    apply field_C1
    have hb : ContDiff ℝ 1 (fun r : ℝ => (realBump r,(0 : ℝ))) := realBump.contDiff.prodMk contDiff_const
    exact hb.contMDiff.comp ((ThinPartFermiRiemannian.radius_analytic ell).of_le (by simp))
  compact := by
    have he : components ell (field ell (bumpComponents ell)) = bumpComponents ell := by
      funext q; exact field_coordinates ell _ q
    rw [he]
    exact bumpComponents_compact ell

theorem genuineTest_unit : components ell (genuineTest ell).field (parameter ell (0,0)) = (1,0) := by
  change globalCoordinates ell (parameter ell (0,0)) (field ell (bumpComponents ell) (parameter ell (0,0))) = _
  rw [field_coordinates]
  unfold bumpComponents ThinPartFermiRiemannian.radius
  rw [parameter_cylinder]
  have h0 : realBump 0 = 1 := realBump.one_of_mem_closedBall (by norm_num [Metric.mem_closedBall,realBump])
  simpa only [ThinPartFermiVolume.projection,h0]

end Bolza.ThinPartFermiWeakGraph

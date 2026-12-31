/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiCovering
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiRiemannian
open Topology MeasureTheory Bundle
open scoped ContDiff Manifold
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent
local notation "P" => 𝓘(ℝ, Plane)

variable (ell : ℝ) [NeZero ell]

theorem chartAt_eq (q : Space ell) : chartAt Plane q = localChart ell (NeZero.ne ell) (cut ell q) := by
  classical
  change preferred ell (NeZero.ne ell) q = _
  unfold preferred cut
  split_ifs <;> rfl

theorem extChartAt_eq (q : Space ell) : (extChartAt P q : Space ell → Plane) = localChart ell (NeZero.ne ell) (cut ell q) := by
  funext z
  change chartAt Plane q z = localChart ell (NeZero.ne ell) (cut ell q) z
  rw [chartAt_eq]

/-- The identity affine overlap derivatives identify the actual raw tangent representatives. -/
theorem globalCoordinates_apply (q : Space ell) (v : TangentSpace P q) :
    globalCoordinates ell q v = v := by
  have h := mfderiv_extChartAt_self (I := P) (x := q)
  rw [extChartAt_eq ell] at h
  exact congrArg (fun L => L v) h

def radius (q : Space ell) : ℝ := (cylinderHomeomorph ell (NeZero.ne ell) q).1

theorem radius_analytic : ContMDiff P 𝓘(ℝ, ℝ) ω (radius ell) := by
  intro q
  have hf : ContDiff ℝ ω (Prod.fst : Plane → ℝ) := contDiff_fst
  have h : ContMDiffAt P 𝓘(ℝ, ℝ) ω (fun z => (localChart ell (NeZero.ne ell) (cut ell q) z).1) q :=
    (hf.contMDiff (localChart ell (NeZero.ne ell) (cut ell q) q)).comp q
      (chart_analytic ell (cut ell q) q (cut_source ell q))
  exact h

def modelForm (r : ℝ) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ell*Real.cosh r)^2 •
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem modelForm_apply (r : ℝ) (v u : Plane) :
    modelForm ell r v u = ThinPartCollarCylinder.metric ell r v u := by
  change v.1*u.1+(ell*Real.cosh r)^2*(v.2*u.2) = _
  unfold ThinPartCollarCylinder.metric
  ring

def metricMap (q : Space ell) : TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ :=
  (modelForm ell (radius ell q)).bilinearComp
    (globalCoordinates ell q).toContinuousLinearMap (globalCoordinates ell q).toContinuousLinearMap

theorem metricMap_apply (q : Space ell) (v u : TangentSpace P q) :
    metricMap ell q v u = fiberMetric ell q v u := by
  change modelForm ell (radius ell q) (globalCoordinates ell q v) (globalCoordinates ell q u) = _
  rw [modelForm_apply]
  rfl

theorem metricMap_symmetric (q : Space ell) (v u : TangentSpace P q) :
    metricMap ell q v u = metricMap ell q u v := by
  simpa only [metricMap_apply] using fiberMetric_symmetric ell q v u

theorem metricMap_positive (q : Space ell) (v : TangentSpace P q) (hv : v ≠ 0) :
    0 < metricMap ell q v v := by
  rw [metricMap_apply]
  exact fiberMetric_positive ell q v hv

set_option synthInstance.maxHeartbeats 100000 in
theorem modelForm_analytic : ContDiff ℝ ω (modelForm ell) := by
  letI : NormedAddCommGroup (Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hs : ContDiff ℝ ω (fun r : ℝ => (ell*Real.cosh r)^2) :=
    (contDiff_const.mul Real.contDiff_cosh).pow 2
  change ContDiff ℝ ω (fun r : ℝ =>
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ell*Real.cosh r)^2 •
        (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let B : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hb : ContDiff ℝ ω (fun t : ℝ => t • B) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight B).contDiff
  exact contDiff_const.add (hb.comp hs)

/-- Boundedness is proved in the original tangent topology; no second norm is installed. -/
theorem metric_unit_bounded (q : Space ell) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace P q | metricMap ell q v v < 1} := by
  let a : ℝ := ell*Real.cosh (radius ell q)
  have ha : a ≠ 0 := mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos _))
  have hp : 0 < |a| := abs_pos.mpr ha
  have hc : IsCompact ((globalCoordinates ell q).symm ''
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-(1/|a|)) (1/|a|))) :=
    (isCompact_Icc.prod isCompact_Icc).image (globalCoordinates ell q).symm.continuous
  apply Bornology.IsVonNBounded.subset ?_ (hc.isVonNBounded ℝ)
  intro v hv
  let c := globalCoordinates ell q v
  change metricMap ell q v v < 1 at hv
  rw [metricMap_apply] at hv
  have h : c.1*c.1 + a^2*c.2*c.2 < 1 := hv
  have h1 : -1 ≤ c.1 ∧ c.1 ≤ 1 := by
    have hn := sq_nonneg (a*c.2)
    constructor <;> nlinarith
  have h2 : -1 ≤ a*c.2 ∧ a*c.2 ≤ 1 := by
    have hn := sq_nonneg c.1
    constructor <;> nlinarith
  have h2' : |c.2| ≤ 1/|a| := (le_div_iff₀ hp).mpr (by
    have hh := abs_le.mpr h2
    simpa only [abs_mul,mul_comm] using hh)
  exact ⟨c,⟨h1,abs_le.mp h2'⟩,(globalCoordinates ell q).symm_apply_apply v⟩

/-- A genuine Riemannian fiber metric with proved topology compatibility. -/
def riemannianMetric : RiemannianMetric (fun q : Space ell => TangentSpace P q) where
  inner := metricMap ell
  symm := metricMap_symmetric ell
  pos := metricMap_positive ell
  continuousAt q := by
    simp_rw [metricMap_apply]
    change ContinuousAt (fun v : TangentSpace P q =>
      (globalCoordinates ell q v).1*(globalCoordinates ell q v).1+
        (ell*Real.cosh (radius ell q))^2*(globalCoordinates ell q v).2*(globalCoordinates ell q v).2) 0
    have hc : ContinuousAt (globalCoordinates ell q) (0 : TangentSpace P q) :=
      (globalCoordinates ell q).continuous.continuousAt
    exact (hc.fst.mul hc.fst).add ((continuousAt_const.mul hc.snd).mul hc.snd)
  isVonNBounded := metric_unit_bounded ell

theorem coordinates_apply (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (v : TangentSpace P q) :
    ThinPartFermiTangent.coordinates ell a q hq v = v := by
  rw [← globalCoordinates_eq ell a q hq,globalCoordinates_apply]

theorem extChart_tangent_apply (q0 q : Space ell) (hq : q ∈ (chartAt Plane q0).source)
    (v : TangentSpace P q) : mfderiv P P (extChartAt P q0) q v = v := by
  rw [extChartAt_eq ell]
  have h : q ∈ (localChart ell (NeZero.ne ell) (cut ell q0)).source := by rwa [← chartAt_eq]
  exact coordinates_apply ell (cut ell q0) q h v

theorem tangent_trivialization_apply (q0 q : Space ell) (hq : q ∈ (chartAt Plane q0).source)
    (v : TangentSpace P q) :
    (trivializationAt Plane (TangentSpace P : Space ell → Type) q0).continuousLinearMapAt ℝ q v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hq]
  exact extChart_tangent_apply ell q0 q hq v

theorem tangent_trivialization_symm (q0 q : Space ell) (hq : q ∈ (chartAt Plane q0).source)
    (v : Plane) :
    (trivializationAt Plane (TangentSpace P : Space ell → Type) q0).symmL ℝ q v = v := by
  have hb : q ∈ (trivializationAt Plane (TangentSpace P : Space ell → Type) q0).baseSet := hq
  have h := (trivializationAt Plane (TangentSpace P : Space ell → Type) q0).continuousLinearMapAt_symmL (R := ℝ) hb v
  rw [tangent_trivialization_apply ell q0 q hq] at h
  exact h

theorem hom_trivialization_apply (q0 q : Space ell) (hq : q ∈ (chartAt Plane q0).source)
    (L : TangentSpace P q →L[ℝ] ℝ) (v : Plane) :
    ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : Space ell => TangentSpace P q →L[ℝ] ℝ) q0).continuousLinearMapAt ℝ q L) v =
        L ((trivializationAt Plane (TangentSpace P : Space ell → Type) q0).symmL ℝ q v) := by
  have hb : q ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun q : Space ell => TangentSpace P q →L[ℝ] ℝ) q0).baseSet := by
    exact ⟨hq,Set.mem_univ q⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates]

theorem metric_trivialization (q0 q : Space ell) (hq : q ∈ (chartAt Plane q0).source) :
    (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
      (fun q : Space ell => TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ) q0
      ⟨q,metricMap ell q⟩).2 = modelForm ell (radius ell q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  simp only [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  rw [hom_trivialization_apply ell q0 q hq]
  rw [tangent_trivialization_symm ell q0 q hq,tangent_trivialization_symm ell q0 q hq]
  change modelForm ell (radius ell q) (globalCoordinates ell q v) (globalCoordinates ell q u) = _
  rw [globalCoordinates_apply,globalCoordinates_apply]

/-- Smoothness is proved in the actual iterated Hom bundle, not assumed from pointwise formulas. -/
theorem metric_section_analytic :
    ContMDiff P ((P).prod 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ)) ω
      (fun q : Space ell => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) q (metricMap ell q)) := by
  intro q0
  rw [contMDiffAt_section_iff]
  have h := ((modelForm_analytic ell).contMDiff.comp (radius_analytic ell)) q0
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt Plane q0).open_source.mem_nhds (mem_chart_source Plane q0)] with q hq
  exact metric_trivialization ell q0 q hq

/-- Constructed analytic Riemannian metric for the actual quotient tangent bundle. -/
def smoothMetric : ContMDiffRiemannianMetric P ω Plane (fun q : Space ell => TangentSpace P q) where
  inner := metricMap ell
  symm := metricMap_symmetric ell
  pos := metricMap_positive ell
  isVonNBounded := metric_unit_bounded ell
  contMDiff := metric_section_analytic ell

def bundle : RiemannianBundle (fun q : Space ell => TangentSpace P q) :=
  ⟨(smoothMetric ell).toRiemannianMetric⟩

open scoped Bundle in
theorem analytic_bundle :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    IsContMDiffRiemannianBundle P ω Plane (fun q : Space ell => TangentSpace P q) := by
  unfold bundle
  infer_instance

open scoped Bundle in
theorem continuous_bundle :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    IsContinuousRiemannianBundle Plane (fun q : Space ell => TangentSpace P q) := by
  unfold bundle
  infer_instance

open scoped Bundle in
theorem installed_inner (q : Space ell) (v u : TangentSpace P q) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    inner ℝ v u = fiberMetric ell q v u := by
  change metricMap ell q v u = fiberMetric ell q v u
  exact metricMap_apply ell q v u

theorem regular_hausdorff : T3Space (Space ell) :=
  (cylinderHomeomorph ell (NeZero.ne ell)).isEmbedding.t3Space

open scoped Bundle in
/-- The constructed metric's intrinsic extended length distance, with the original topology. -/
def lengthSpace : EMetricSpace (Space ell) := by
  letI : T3Space (Space ell) := regular_hausdorff ell
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
  letI : IsContinuousRiemannianBundle Plane (fun q : Space ell => TangentSpace P q) := continuous_bundle ell
  exact EMetricSpace.ofRiemannianMetric P (Space ell)

theorem lengthSpace_topology :
    (lengthSpace ell).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Space ell)) := rfl

open scoped Bundle in
theorem lengthSpace_riemannian :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    letI : EMetricSpace (Space ell) := lengthSpace ell
    IsRiemannianManifold P (Space ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
  letI : EMetricSpace (Space ell) := lengthSpace ell
  exact ⟨fun _ _ => rfl⟩

open scoped Bundle in
theorem trialGradient_norm_sq (w : ℝ) (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    ‖trialGradient ell w q‖^2 = (radialGradient ell (NeZero.ne ell) w q)^2 := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
  rw [← real_inner_self_eq_norm_sq]
  change metricMap ell q (trialGradient ell w q) (trialGradient ell w q) = _
  rw [metricMap_apply,trialGradient_energy]

open scoped Bundle in
theorem trialGradient_norm_integrable (w : ℝ) (hell : 0 < ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    Integrable (fun q => ‖trialGradient ell w q‖^2) (area ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
  simp_rw [trialGradient_norm_sq]
  have h := radialGradient_memLp ell hell w
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

open scoped Bundle in
theorem trialGradient_norm_energy (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    (∫ q, ‖trialGradient ell w q‖^2 ∂area ell) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
  simp_rw [trialGradient_norm_sq]
  exact radial_energy ell hell w hw

set_option maxHeartbeats 800000 in
open scoped Bundle in
theorem installed_projection_inner (z : UpperHalfPlane)
    (v u : TangentSpace 𝓘(ℝ, ℂ) z) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    inner ℝ (mfderiv 𝓘(ℝ, ℂ) P (quotientMap ell) z v)
      (mfderiv 𝓘(ℝ, ℂ) P (quotientMap ell) z u) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
  exact (installed_inner ell (quotientMap ell z)
    (mfderiv 𝓘(ℝ, ℂ) P (quotientMap ell) z v)
    (mfderiv 𝓘(ℝ, ℂ) P (quotientMap ell) z u)).trans
    (ThinPartFermiCovering.quotientMap_tangent_metric ell z v u)

open scoped Bundle in
theorem installed_frame (q : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := bundle ell
    inner ℝ (radialFrame ell q) (radialFrame ell q) = 1 ∧
      inner ℝ (angularFrame ell q) (angularFrame ell q) = 1 ∧
      inner ℝ (radialFrame ell q) (angularFrame ell q) = 0 := by
  change metricMap ell q (radialFrame ell q) (radialFrame ell q) = 1 ∧
    metricMap ell q (angularFrame ell q) (angularFrame ell q) = 1 ∧
    metricMap ell q (radialFrame ell q) (angularFrame ell q) = 0
  simpa only [metricMap_apply] using frame_orthonormal ell q

end Bolza.ThinPartFermiRiemannian

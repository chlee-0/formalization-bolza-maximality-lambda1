/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientCharts
public import Bolza.ThinPartHyperbolicDistance

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientMetric
open Topology MeasureTheory Filter Set Bundle
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi ThinPartFermiCovering ThinPartFermiPaths ThinPartHyperbolicDistance
open ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Native hyperbolic distance determines the normalized ambient displacement exactly. -/
theorem displacement_isometry (g : ℍ ≃ᵢ ℍ) (z u : ℍ) :
    dist (g z : ℂ) (g u : ℂ)/Real.sqrt ((g z).im*(g u).im) =
      dist (z : ℂ) (u : ℂ)/Real.sqrt (z.im*u.im) := by
  have h := congrArg (fun d : ℝ => Real.sinh (d/2)) (g.dist_eq z u)
  rw [UpperHalfPlane.sinh_half_dist,UpperHalfPlane.sinh_half_dist] at h
  linear_combination 2*h

/-- The same exact native-distance identity holds for normalized actual path slopes. -/
theorem slope_isometry (g : ℍ ≃ᵢ ℍ) (G : ℝ → ℍ) (t s : ℝ) :
    ‖slope (ambient (g ∘ G)) t s‖/Real.sqrt ((g (G t)).im*(g (G s)).im) =
      ‖slope (ambient G) t s‖/Real.sqrt ((G t).im*(G s).im) := by
  have h := displacement_isometry g (G s) (G t)
  rw [mul_comm (g (G s)).im,mul_comm (G s).im,dist_eq_norm,dist_eq_norm] at h
  change ‖(s-t)⁻¹ • ((g (G s) : ℂ)-(g (G t) : ℂ))‖/_ =
    ‖(s-t)⁻¹ • ((G s : ℂ)-(G t : ℂ))‖/_
  rw [norm_smul,norm_smul,mul_div_assoc,mul_div_assoc,h]

/-- Conformal speed is derived from native isometry and C1 regularity, not assumed. -/
theorem speed_isometry (g : ℍ ≃ᵢ ℍ) (hg : ContMDiff C C 1 g)
    (G : ℝ → ℍ) (hG : ContMDiff IR C 1 G) (t : ℝ) :
    speed (g ∘ G) t = speed G t := by
  have hh := norm_slope_limit (g ∘ G) (hg.comp hG) t
  have he : (fun s => ‖slope (ambient (g ∘ G)) t s‖/Real.sqrt ((g (G t)).im*(g (G s)).im)) =
      (fun s => ‖slope (ambient G) t s‖/Real.sqrt ((G t).im*(G s).im)) :=
    funext (slope_isometry g G t)
  change Tendsto (fun s => ‖slope (ambient (g ∘ G)) t s‖/Real.sqrt ((g (G t)).im*(g (G s)).im))
    (nhdsWithin t (Ioi t)) (nhds (speed (g ∘ G) t)) at hh
  rw [he] at hh
  exact tendsto_nhds_unique hh (norm_slope_limit G hG t)

theorem hyperbolicSpeed_isometry (g : ℍ ≃ᵢ ℍ) (hg : ContMDiff C C 1 g)
    (G : ℝ → ℍ) (hG : ContMDiff IR C 1 G) (t : ℝ) :
    hyperbolicSpeed (g ∘ G) t = hyperbolicSpeed G t := by
  rw [hyperbolicSpeed_eq_speed _ (hg.comp hG),hyperbolicSpeed_eq_speed G hG]
  exact speed_isometry g hg G hG t

/-- An actual globally analytic curve realizing each Fermi tangent. -/
def tangentPath (p v : Plane) (t : ℝ) : ℍ := lift 1 (p+t • v)

theorem tangentPath_analytic (p v : Plane) : ContMDiff IR C ω (tangentPath p v) :=
  (lift_analytic 1).comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff

theorem tangentPath_zero (p v : Plane) : tangentPath p v 0 = lift 1 p := by
  simp [tangentPath]

theorem tangentPath_velocity (p v : Plane) :
    mfderiv IR C (tangentPath p v) 0 1 = liftTangent 1 p v := by
  have hf : ContDiff ℝ ω (fun t : ℝ => p+t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((lift_analytic 1).mdifferentiable (by simp) p)
    (hf.contMDiff.mdifferentiable (by simp) 0) (by simp : p+(0:ℝ) • v = p) (1:ℝ)
  change mfderiv IR C (tangentPath p v) 0 1 =
    mfderiv P C (lift 1) p (mfderiv IR P (fun t : ℝ => p+t • v) 0 1) at h
  rw [ThinPartFermiPaths.affine_differential p v 0] at h
  exact h

theorem upperMetric_nonneg (z : ℍ) (v : Plane) : 0 ≤ upperMetric z v v := by
  unfold upperMetric
  exact div_nonneg (by nlinarith [sq_nonneg v.1,sq_nonneg v.2]) (sq_nonneg _)

theorem upperMetric_positive (z : ℍ) (v : Plane) (hv : v ≠ 0) : 0 < upperMetric z v v := by
  have hs : 0 < v.1*v.1+v.2*v.2 := by
    by_contra hn
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  exact div_pos hs (sq_pos_of_pos z.im_pos)

/-- Literal tangent metric evaluation with a fixed scalar codomain. -/
def upperTangentMetric (z : ℍ) (v u : ℂ) : ℝ :=
  upperMetric z (realTangent z v) (realTangent z u)

/-- Every actual tangent norm is preserved by the differential of a C1 native isometry. -/
theorem isometry_metric_diagonal (g : ℍ ≃ᵢ ℍ) (hg : ContMDiff C C 1 g)
    (z : ℍ) (v : TangentSpace C z) :
    upperMetric (g z) (realTangent (g z) (mfderiv C C g z v))
      (realTangent (g z) (mfderiv C C g z v)) = upperMetric z (realTangent z v) (realTangent z v) := by
  obtain ⟨p,rfl⟩ := (homeomorph 1 one_ne_zero).surjective z
  obtain ⟨u,rfl⟩ := (liftTangent 1 p).surjective v
  have hp : ContMDiff IR C 1 (tangentPath p u) := (tangentPath_analytic p u).of_le (by simp)
  have h := hyperbolicSpeed_isometry g hg (tangentPath p u) hp 0
  have hv := mfderiv_comp_apply_of_eq (0:ℝ) (hg.mdifferentiable (by simp) (lift 1 p))
    (hp.mdifferentiable (by simp) 0) (tangentPath_zero p u) (1:ℝ)
  rw [tangentPath_velocity] at hv
  unfold hyperbolicSpeed at h
  change Real.sqrt (upperTangentMetric ((g ∘ tangentPath p u) 0)
    (mfderiv IR C (g ∘ tangentPath p u) 0 1) (mfderiv IR C (g ∘ tangentPath p u) 0 1)) =
    Real.sqrt (upperTangentMetric (tangentPath p u 0)
      (mfderiv IR C (tangentPath p u) 0 1) (mfderiv IR C (tangentPath p u) 0 1)) at h
  simp only [Function.comp_apply,tangentPath_zero] at h
  have hl := congrArg (fun v : ℂ => Real.sqrt (upperTangentMetric (g (lift 1 p)) v v)) hv
  have hr := congrArg (fun v : ℂ => Real.sqrt (upperTangentMetric (lift 1 p) v v))
    (tangentPath_velocity p u)
  have hh := hl.symm.trans (h.trans hr)
  have hs := congrArg (fun a : ℝ => a^2) hh
  unfold upperTangentMetric at hs
  rw [Real.sq_sqrt (upperMetric_nonneg _ _),Real.sq_sqrt (upperMetric_nonneg _ _)] at hs
  exact hs

theorem upperMetric_polarization (z : ℍ) (v u : Plane) :
    2*upperMetric z v u = upperMetric z (v+u) (v+u)-upperMetric z v v-upperMetric z u u := by
  simp only [upperMetric,Prod.fst_add,Prod.snd_add]
  ring

/-- Polarization gives the full actual bilinear tangent metric invariance. -/
theorem isometry_metric (g : ℍ ≃ᵢ ℍ) (hg : ContMDiff C C 1 g)
    (z : ℍ) (v u : TangentSpace C z) :
    upperMetric (g z) (realTangent (g z) (mfderiv C C g z v))
      (realTangent (g z) (mfderiv C C g z u)) = upperMetric z (realTangent z v) (realTangent z u) := by
  have hv := isometry_metric_diagonal g hg z v
  have hu := isometry_metric_diagonal g hg z u
  have hs := isometry_metric_diagonal g hg z (v+u)
  simp only [map_add] at hs
  have hp := upperMetric_polarization (g z)
    (realTangent (g z) (mfderiv C C g z v)) (realTangent (g z) (mfderiv C C g z u))
  have hq := upperMetric_polarization z (realTangent z v) (realTangent z u)
  linarith

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

theorem preferred_source (h : LocalDisjoint Γ) (q : Ambient Γ) :
    q ∈ (branch Γ h q.out).source := by
  have hh := branch_source Γ h q.out
  simpa only [ambientProjection,Quotient.out_eq] using hh

/-- Actual inverse projection derivative, on an actual branch domain. -/
def liftedTangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (q : Ambient Γ)
    (hq : q ∈ (branch Γ h z).source) :
    letI := chartedSpace Γ h
    TangentSpace P q ≃L[ℝ] TangentSpace C (branch Γ h z q) := by
  letI := chartedSpace Γ h
  exact (branch_differentiable Γ h ha z).mfderiv hq

/-- The explicit physical hyperbolic bilinear coefficient as a continuous bilinear map. -/
def upperForm (z : ℍ) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (1/z.im^2) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem upperForm_apply (z : ℍ) (v u : Plane) : upperForm z v u = upperMetric z v u := by
  change (1/z.im^2)*(v.1*u.1+v.2*u.2) = _
  unfold upperMetric
  ring

/-- A selected actual local lift defines the ambient form; independence is derived below. -/
def metricMap (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ := by
  letI := chartedSpace Γ h
  let L := (realTangent (branch Γ h q.out q)).toContinuousLinearMap.comp
    (liftedTangent Γ h ha q.out q (preferred_source Γ h q)).toContinuousLinearMap
  exact (upperForm (branch Γ h q.out q)).bilinearComp L L

theorem metricMap_apply (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ)
    (v u : Plane) :
    letI := chartedSpace Γ h
    metricMap Γ h ha q v u = upperMetric (branch Γ h q.out q)
      (realTangent (branch Γ h q.out q) (mfderiv P C (branch Γ h q.out) q v))
      (realTangent (branch Γ h q.out q) (mfderiv P C (branch Γ h q.out) q u)) := by
  letI := chartedSpace Γ h
  exact upperForm_apply _ _ _

/-- The actual derivative of a branch change is the derivative of one fixed deck map. -/
theorem branch_tangent_deck (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ)
    (hu : ambientProjection Γ u ∈ (branch Γ h z).source) :
    letI := chartedSpace Γ h
    ∃ g : Γ, branch Γ h z (ambientProjection Γ u) = (g : ℍ ≃ᵢ ℍ) u ∧
      ∀ v : TangentSpace C u,
        mfderiv P C (branch Γ h z) (ambientProjection Γ u)
          (mfderiv C P (ambientProjection Γ) u v) = mfderiv C C (g : ℍ ≃ᵢ ℍ) u v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  obtain ⟨g,hg⟩ := branch_change_germ Γ h z u hu
  refine ⟨g,hg.eq_of_nhds,?_⟩
  have hd := hg.mfderiv_eq (I := C) (I' := C)
  change mfderiv C C (fun v => branch Γ h z (ambientProjection Γ v)) u =
    mfderiv C C (g : ℍ ≃ᵢ ℍ) u at hd
  intro v
  have hc := mfderiv_comp_apply_of_eq u
    ((branch_analytic Γ h ha z _ hu).mdifferentiableAt (by simp))
    ((projection_analytic Γ h ha).mdifferentiable (by simp) u) rfl v
  calc
    _ = mfderiv C C (fun v => branch Γ h z (ambientProjection Γ v)) u v := hc.symm
    _ = _ := congrArg (fun L => L v) hd

/-- The ambient metric pulls back to the actual hyperbolic tangent metric at every lift. -/
theorem metric_projection (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (v u : TangentSpace C z) :
    letI := chartedSpace Γ h
    metricMap Γ h ha (ambientProjection Γ z)
      (mfderiv C P (ambientProjection Γ) z v) (mfderiv C P (ambientProjection Γ) z u) =
      upperMetric z (realTangent z v) (realTangent z u) := by
  letI := chartedSpace Γ h
  obtain ⟨g,hg,hd⟩ := branch_tangent_deck Γ h ha (ambientProjection Γ z).out z
    (preferred_source Γ h (ambientProjection Γ z))
  rw [metricMap_apply,hd v,hd u,hg]
  exact isometry_metric (g : ℍ ≃ᵢ ℍ) ((ha g).of_le (by simp)) z v u

theorem metric_symmetric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ)
    (v u : Plane) : metricMap Γ h ha q v u = metricMap Γ h ha q u v := by
  rw [metricMap_apply,metricMap_apply]
  unfold upperMetric
  ring

theorem metric_positive (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ)
    (v : Plane) (hv : v ≠ 0) : 0 < metricMap Γ h ha q v v := by
  letI := chartedSpace Γ h
  rw [metricMap_apply]
  apply upperMetric_positive
  intro hz
  have ht := (realTangent (branch Γ h q.out q)).injective (hz.trans (map_zero _).symm)
  apply hv
  apply (liftedTangent Γ h ha q.out q (preferred_source Γ h q)).injective
  change mfderiv P C (branch Γ h q.out) q v = mfderiv P C (branch Γ h q.out) q 0
  rw [map_zero]
  exact ht

/-- Any actual local lift gives the same ambient form, including arbitrary chart pairs. -/
theorem metric_in_branch (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (q : Ambient Γ) (hq : q ∈ (branch Γ h z).source) (v u : Plane) :
    letI := chartedSpace Γ h
    metricMap Γ h ha q v u = upperMetric (branch Γ h z q)
      (realTangent (branch Γ h z q) (mfderiv P C (branch Γ h z) q v))
      (realTangent (branch Γ h z q) (mfderiv P C (branch Γ h z) q u)) := by
  letI := chartedSpace Γ h
  have hp := branch_section Γ h z q hq
  have hc := (branch_differentiable Γ h ha z).symm_comp_deriv hq
  rw [branch_symm Γ h z] at hc
  have hv : mfderiv C P (ambientProjection Γ) (branch Γ h z q)
      (mfderiv P C (branch Γ h z) q v) = v := by
    have hh := congrArg (fun L => L v) hc
    exact hh
  have hu : mfderiv C P (ambientProjection Γ) (branch Γ h z q)
      (mfderiv P C (branch Γ h z) q u) = u := by
    have hh := congrArg (fun L => L u) hc
    exact hh
  have hh := metric_projection Γ h ha (branch Γ h z q)
    (mfderiv P C (branch Γ h z) q v) (mfderiv P C (branch Γ h z) q u)
  have he := congrArg₂ (fun a b : Plane => metricMap Γ h ha (ambientProjection Γ (branch Γ h z q)) a b) hv hu
  have ht := he.symm.trans hh
  change metricMap Γ h ha (ambientProjection Γ (branch Γ h z q)) v u = _ at ht
  have heq := congrArg (fun r : Ambient Γ => metricMap Γ h ha r v u) hp
  exact heq.symm.trans ht

/-- The actual descended cylinder tangent map preserves the full bilinear metric. -/
theorem metric_cylinder (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ) (q : ThinPartFermiQuotient.Space ell)
    (v u : Plane) :
    letI := chartedSpace Γ h
    metricMap Γ h ha (ambientMap ell Γ hΓ q)
      (mfderiv P P (ambientMap ell Γ hΓ) q v) (mfderiv P P (ambientMap ell Γ hΓ) q u) =
      ThinPartFermiTangent.fiberMetric ell q v u := by
  letI := chartedSpace Γ h
  obtain ⟨z,rfl⟩ := (ThinPartFermiQuotient.quotientMap_openQuotient ell (NeZero.ne ell)).surjective q
  obtain ⟨v0,rfl⟩ := (quotientMap_tangent_bijective ell z).2 v
  obtain ⟨u0,rfl⟩ := (quotientMap_tangent_bijective ell z).2 u
  have hv := ambientMap_projection_tangent Γ h ha ell hΓ z v0
  have hu := ambientMap_projection_tangent Γ h ha ell hΓ z u0
  have he := congrArg₂ (fun a b : Plane => metricMap Γ h ha (ambientProjection Γ z) a b) hv hu
  exact he.trans ((metric_projection Γ h ha z v0 u0).trans
    (quotientMap_tangent_metric ell z v0 u0).symm)

/-- Actual inverse-chart derivative, computed through the analytic projection and Fermi lift. -/
theorem chart_inverse_tangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (z : ℍ) (p v : Plane) :
    letI := chartedSpace Γ h
    mfderiv P P (ThinPartAmbientCharts.localChart Γ h z).symm p v =
      mfderiv C P (ambientProjection Γ) (lift 1 p) (liftTangent 1 p v) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hc := mfderiv_comp_apply_of_eq p
    ((projection_analytic Γ h ha).mdifferentiable (by simp) (lift 1 p))
    ((lift_analytic 1).mdifferentiable (by simp) p) rfl v
  have he : ((ThinPartAmbientCharts.localChart Γ h z).symm : Plane → Ambient Γ) =
      (ambientProjection Γ) ∘ (lift 1) := funext (ThinPartAmbientCharts.localChart_symm Γ h z)
  rw [← he] at hc
  exact hc

/-- Every actual inverse chart pulls the ambient form back to the literal Fermi coefficient. -/
theorem metric_chart (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (z : ℍ) (p v u : Plane) :
    letI := chartedSpace Γ h
    metricMap Γ h ha ((ThinPartAmbientCharts.localChart Γ h z).symm p)
      (mfderiv P P (ThinPartAmbientCharts.localChart Γ h z).symm p v)
      (mfderiv P P (ThinPartAmbientCharts.localChart Γ h z).symm p u) =
      ThinPartCollarCylinder.metric 1 p.1 v u := by
  letI := chartedSpace Γ h
  have hv := chart_inverse_tangent Γ h ha z p v
  have hu := chart_inverse_tangent Γ h ha z p u
  have he := congrArg₂ (fun a b : Plane => metricMap Γ h ha (ambientProjection Γ (lift 1 p)) a b) hv hu
  have hm := metric_projection Γ h ha (lift 1 p) (liftTangent 1 p v) (liftTangent 1 p u)
  have hf := pullback_metric 1 p v u
  rw [actual_fderiv] at hf
  rw [lift_realTangent,lift_realTangent] at hm
  have hp := ThinPartAmbientCharts.localChart_symm Γ h z p
  have hq := congrArg (fun r : Ambient Γ => metricMap Γ h ha r
    (mfderiv P P (ThinPartAmbientCharts.localChart Γ h z).symm p v)
    (mfderiv P P (ThinPartAmbientCharts.localChart Γ h z).symm p u)) hp
  exact hq.trans (he.trans (hm.trans hf))

/-- The metric unit ball is bounded in the original actual tangent topology. -/
theorem metric_unit_bounded (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    Bornology.IsVonNBounded ℝ {v : TangentSpace P q | metricMap Γ h ha q v v < 1} := by
  letI := chartedSpace Γ h
  let z := branch Γ h q.out q
  let L : TangentSpace P q ≃L[ℝ] Plane :=
    (liftedTangent Γ h ha q.out q (preferred_source Γ h q)).trans (realTangent z)
  have hc : IsCompact (L.symm '' (Icc (-z.im) z.im ×ˢ Icc (-z.im) z.im)) :=
    (isCompact_Icc.prod isCompact_Icc).image L.symm.continuous
  apply Bornology.IsVonNBounded.subset ?_ (hc.isVonNBounded ℝ)
  intro v hv
  change metricMap Γ h ha q v v < 1 at hv
  rw [metricMap_apply] at hv
  have hm : ((L v).1*(L v).1+(L v).2*(L v).2)/z.im^2 < 1 := hv
  have hs : (L v).1*(L v).1+(L v).2*(L v).2 < z.im^2 :=
    (div_lt_one (sq_pos_of_pos z.im_pos)).mp hm
  have h1 : -z.im ≤ (L v).1 ∧ (L v).1 ≤ z.im := by
    constructor <;> nlinarith [sq_nonneg (L v).1,sq_nonneg (L v).2,z.im_pos]
  have h2 : -z.im ≤ (L v).2 ∧ (L v).2 ≤ z.im := by
    constructor <;> nlinarith [sq_nonneg (L v).1,sq_nonneg (L v).2,z.im_pos]
  exact ⟨L v,⟨h1,h2⟩,L.symm_apply_apply v⟩

/-- A constructed topology-compatible Riemannian fiber metric on the actual ambient quotient. -/
def riemannianMetric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    RiemannianMetric (fun q : Ambient Γ => TangentSpace P q) := by
  letI := chartedSpace Γ h
  refine { inner := metricMap Γ h ha
           symm := metric_symmetric Γ h ha
           pos := metric_positive Γ h ha
           isVonNBounded := metric_unit_bounded Γ h ha
           continuousAt := ?_ }
  intro q
  let L := (realTangent (branch Γ h q.out q)).toContinuousLinearMap.comp
    (liftedTangent Γ h ha q.out q (preferred_source Γ h q)).toContinuousLinearMap
  have hc : ContinuousAt L (0 : TangentSpace P q) := L.continuous.continuousAt
  simp_rw [metricMap_apply]
  change ContinuousAt (fun v : TangentSpace P q =>
    ((L v).1*(L v).1+(L v).2*(L v).2)/(branch Γ h q.out q).im^2) 0
  exact ((hc.fst.mul hc.fst).add (hc.snd.mul hc.snd)).div_const _

/-- Genuine normalized core tangent in the actual cyclic ambient model. -/
theorem genuine_cyclic_unit (ell : ℝ) [NeZero ell] :
    let h := cyclic_localDisjoint ell
    let ha := cyclic_analytic ell
    letI := chartedSpace (periodGroup ell) h
    let v := mfderiv C P (ambientProjection (periodGroup ell)) UpperHalfPlane.I
      ((complexTangent UpperHalfPlane.I).symm 1)
    metricMap (periodGroup ell) h ha (ambientProjection (periodGroup ell) UpperHalfPlane.I) v v = 1 := by
  let h := cyclic_localDisjoint ell
  let ha := cyclic_analytic ell
  letI := chartedSpace (periodGroup ell) h
  dsimp only
  have hm := metric_projection (periodGroup ell) h ha UpperHalfPlane.I
    ((complexTangent UpperHalfPlane.I).symm 1) ((complexTangent UpperHalfPlane.I).symm 1)
  have hv : realTangent UpperHalfPlane.I ((complexTangent UpperHalfPlane.I).symm 1) = (1,0) := by
    change Complex.equivRealProdCLM (complexTangent UpperHalfPlane.I
      ((complexTangent UpperHalfPlane.I).symm 1)) = (1,0)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hv] at hm
  norm_num [upperMetric] at hm
  exact hm

/-- The chosen actual ambient chart is the extended chart for the real self-model. -/
theorem extChartAt_eq (h : LocalDisjoint Γ) (q0 : Ambient Γ) :
    letI := chartedSpace Γ h
    (extChartAt P q0 : Ambient Γ → Plane) = ThinPartAmbientCharts.localChart Γ h q0.out := by
  letI := chartedSpace Γ h
  rfl

theorem inverse_trivialization (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q0 q : Ambient Γ) (hq : q ∈ (ThinPartAmbientCharts.localChart Γ h q0.out).source) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    (trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0).symmL ℝ q =
      mfderiv P P (ThinPartAmbientCharts.localChart Γ h q0.out).symm
        (ThinPartAmbientCharts.localChart Γ h q0.out q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have ht : q ∈ (chartAt Plane q0).source := hq
  rw [TangentBundle.symmL_trivializationAt ht]
  have he : ((extChartAt P q0).symm : Plane → Ambient Γ) =
      (ThinPartAmbientCharts.localChart Γ h q0.out).symm := by funext p; rfl
  have hr : Set.range (P : Plane → Plane) = Set.univ := by ext p; simp
  rw [he,extChartAt_eq Γ h q0,hr,mfderivWithin_univ]

theorem hom_trivialization_apply (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q0 q : Ambient Γ) (hq : q ∈ (ThinPartAmbientCharts.localChart Γ h q0.out).source)
    (L : Plane →L[ℝ] ℝ) (v : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : Ambient Γ => TangentSpace P q →L[ℝ] ℝ) q0).continuousLinearMapAt ℝ q L) v =
      L ((trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0).symmL ℝ q v) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hb : q ∈ (trivializationAt (Plane →L[ℝ] ℝ)
      (fun q : Ambient Γ => TangentSpace P q →L[ℝ] ℝ) q0).baseSet := ⟨hq,Set.mem_univ q⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates]
  rfl

/-- The actual iterated Hom-bundle coordinates are the analytic Fermi model form. -/
theorem metric_trivialization (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q0 q : Ambient Γ) (hq : q ∈ (ThinPartAmbientCharts.localChart Γ h q0.out).source) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
      (fun q : Ambient Γ => TangentSpace P q →L[ℝ] TangentSpace P q →L[ℝ] ℝ) q0
      ⟨q,metricMap Γ h ha q⟩).2 =
      ThinPartFermiRiemannian.modelForm 1 (ThinPartAmbientCharts.localChart Γ h q0.out q).1 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  simp only [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  rw [hom_trivialization_apply Γ h ha q0 q hq]
  rw [inverse_trivialization Γ h ha q0 q hq]
  have hm := metric_chart Γ h ha q0.out (ThinPartAmbientCharts.localChart Γ h q0.out q) v u
  have hp := (ThinPartAmbientCharts.localChart Γ h q0.out).left_inv hq
  have hh := congrArg (fun r : Ambient Γ => metricMap Γ h ha r
    (mfderiv P P (ThinPartAmbientCharts.localChart Γ h q0.out).symm
      (ThinPartAmbientCharts.localChart Γ h q0.out q) v)
    (mfderiv P P (ThinPartAmbientCharts.localChart Γ h q0.out).symm
      (ThinPartAmbientCharts.localChart Γ h q0.out q) u)) hp
  exact hh.symm.trans (hm.trans (ThinPartFermiRiemannian.modelForm_apply 1 _ v u).symm)

/-- Actual analytic regularity in the iterated Hom bundle is derived from every chart law. -/
theorem metric_section_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P ((P).prod 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ)) ω
      (fun q : Ambient Γ => TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ) q (metricMap Γ h ha q)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro q0
  rw [contMDiffAt_section_iff]
  have hq : q0 ∈ (ThinPartAmbientCharts.localChart Γ h q0.out).source := mem_chart_source Plane q0
  have hs := (ThinPartAmbientCharts.chart_analytic Γ h ha q0.out q0 hq)
  have hr : ContMDiffAt P IR ω (fun q => (ThinPartAmbientCharts.localChart Γ h q0.out q).1) q0 :=
    (contDiff_fst.contMDiff _).comp q0 hs
  have hm := ((ThinPartFermiRiemannian.modelForm_analytic 1).contMDiff _).comp q0 hr
  apply hm.congr_of_eventuallyEq
  filter_upwards [(ThinPartAmbientCharts.localChart Γ h q0.out).open_source.mem_nhds hq] with q hq
  exact metric_trivialization Γ h ha q0 q hq

/-- The actual ambient quotient now has a constructed analytic Riemannian bundle. -/
def smoothMetric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiffRiemannianMetric P ω Plane (fun q : Ambient Γ => TangentSpace P q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact { inner := metricMap Γ h ha
          symm := metric_symmetric Γ h ha
          pos := metric_positive Γ h ha
          isVonNBounded := metric_unit_bounded Γ h ha
          contMDiff := metric_section_analytic Γ h ha }

def bundle (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact ⟨(smoothMetric Γ h ha).toRiemannianMetric⟩

open scoped Bundle in
theorem analytic_bundle (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
    IsContMDiffRiemannianBundle P ω Plane (fun q : Ambient Γ => TangentSpace P q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  unfold bundle
  infer_instance

open scoped Bundle in
theorem installed_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ)
    (v u : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
    @inner ℝ (TangentSpace P q) _ v u = metricMap Γ h ha q v u := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
  rfl

open scoped Bundle in
/-- Installed ambient inner products have the actual native hyperbolic projection law. -/
theorem installed_projection_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (z : ℍ) (v u : TangentSpace C z) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
    @inner ℝ (TangentSpace P (ambientProjection Γ z)) _
      (mfderiv C P (ambientProjection Γ) z v) (mfderiv C P (ambientProjection Γ) z u) =
      upperMetric z (realTangent z v) (realTangent z u) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
  change metricMap Γ h ha (ambientProjection Γ z)
    (mfderiv C P (ambientProjection Γ) z v) (mfderiv C P (ambientProjection Γ) z u) = _
  exact metric_projection Γ h ha z v u

open scoped Bundle in
/-- Installed ambient inner products identify the actual collar tangent metric. -/
theorem installed_cylinder_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ) (q : ThinPartFermiQuotient.Space ell)
    (v u : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
    @inner ℝ (TangentSpace P (ambientMap ell Γ hΓ q)) _
      (mfderiv P P (ambientMap ell Γ hΓ) q v) (mfderiv P P (ambientMap ell Γ hΓ) q u) =
      ThinPartFermiTangent.fiberMetric ell q v u := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := bundle Γ h ha
  change metricMap Γ h ha (ambientMap ell Γ hΓ q)
    (mfderiv P P (ambientMap ell Γ hΓ) q v) (mfderiv P P (ambientMap ell Γ hΓ) q u) = _
  exact metric_cylinder Γ h ha ell hΓ q v u

end Bolza.ThinPartAmbientMetric

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiQuotient
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiTangent
open Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open ThinPartFermi ThinPartFermiQuotient

local notation "P" => 𝓘(ℝ, Plane)

variable (ell : ℝ) [NeZero ell]

theorem chart_mem (a : ℝ) : localChart ell (NeZero.ne ell) a ∈ atlas Plane (Space ell) :=
  ⟨a,rfl⟩

theorem chart_analytic (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    ContMDiffAt P P ω (localChart ell (NeZero.ne ell) a) q :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem ell a)) hq

theorem inverse_chart_analytic (a : ℝ) (p : Plane)
    (hp : p ∈ (localChart ell (NeZero.ne ell) a).target) :
    ContMDiffAt P P ω (localChart ell (NeZero.ne ell) a).symm p :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem ell a)) hp

/-- Actual periodic parametrization of the genuine hyperbolic orbit quotient. -/
def parameter (p : Plane) : Space ell := quotientMap ell (lift ell p)

theorem parameter_eq_inverse_chart (a : ℝ) :
    parameter ell = (localChart ell (NeZero.ne ell) a).symm :=
  funext (fun p => (localChart_symm ell (NeZero.ne ell) a p).symm)

/-- Analyticity holds across every angular cut by using a chart centered at the point. -/
theorem parameter_analytic : ContMDiff P P ω (parameter ell) := by
  intro p
  rw [parameter_eq_inverse_chart ell (p.2-1/2)]
  apply inverse_chart_analytic
  rw [localChart_target]
  exact ⟨Set.mem_univ _,by constructor <;> linarith⟩

/-- These are actual chart differentials, including their actual inverse maps. -/
def coordinates (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    TangentSpace P q ≃L[ℝ] Plane :=
  (mdifferentiable_of_mem_atlas (I := P) (chart_mem ell a)).mfderiv hq

theorem chart_radial (a : ℝ) (q : Space ell) :
    (localChart ell (NeZero.ne ell) a q).1 = (cylinderHomeomorph ell (NeZero.ne ell) q).1 := rfl

/-- The actual identity transition derivative makes tangent coordinates independent of the cut. -/
theorem coordinates_agree (a b : ℝ) (q : Space ell)
    (ha : q ∈ (localChart ell (NeZero.ne ell) a).source)
    (hb : q ∈ (localChart ell (NeZero.ne ell) b).source) (v : TangentSpace P q) :
    coordinates ell b q hb v = coordinates ell a q ha v := by
  have he := mdifferentiable_of_mem_atlas (I := P) (chart_mem ell a)
  have hf := mdifferentiable_of_mem_atlas (I := P) (chart_mem ell b)
  have h := mfderiv_comp_apply_of_eq (localChart ell (NeZero.ne ell) a q)
    (hf.mdifferentiableAt hb)
    (he.mdifferentiableAt_symm ((localChart ell (NeZero.ne ell) a).map_source ha))
    ((localChart ell (NeZero.ne ell) a).left_inv ha) (coordinates ell a q ha v)
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (transition ell (NeZero.ne ell) a b)
      (localChart ell (NeZero.ne ell) a q) (coordinates ell a q ha v) =
    coordinates ell b q hb ((coordinates ell a q ha).symm (coordinates ell a q ha v)) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  have hc : ((localChart ell (NeZero.ne ell) a q).2 : UnitAddCircle) ≠ (b : UnitAddCircle) := by
    have hq := hb
    rw [localChart_source] at hq
    have hz := congrArg (fun z : Space ell => (cylinderHomeomorph ell (NeZero.ne ell) z).2)
      ((localChart ell (NeZero.ne ell) a).left_inv ha)
    rw [localChart_symm,cylinderHomeomorph_mk,project_lift ell (NeZero.ne ell)] at hz
    change ((localChart ell (NeZero.ne ell) a q).2 : UnitAddCircle) =
      (cylinderHomeomorph ell (NeZero.ne ell) q).2 at hz
    rwa [hz]
  rw [(transition_hasFDerivAt ell (NeZero.ne ell) a b _ hc).fderiv] at h
  exact h.symm

/-- An explicit choice of a valid cut, rather than an assumed global frame. -/
def cut (q : Space ell) : ℝ := by
  classical
  exact if q ∈ (localChart ell (NeZero.ne ell) 0).source then 0 else 1/2

theorem cut_source (q : Space ell) : q ∈ (localChart ell (NeZero.ne ell) (cut ell q)).source := by
  classical
  unfold cut
  split_ifs with h
  · exact h
  · exact (chart_cover ell (NeZero.ne ell) q).resolve_left h

def globalCoordinates (q : Space ell) : TangentSpace P q ≃L[ℝ] Plane :=
  coordinates ell (cut ell q) q (cut_source ell q)

theorem globalCoordinates_eq (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (v : TangentSpace P q) :
    globalCoordinates ell q v = coordinates ell a q hq v :=
  coordinates_agree ell a (cut ell q) q hq (cut_source ell q) v

theorem parameter_chart_eventually (a : ℝ) (p : Plane) (hp : p.2 ∈ Set.Ioo a (a+1)) :
    (fun z => localChart ell (NeZero.ne ell) a (parameter ell z)) =ᶠ[nhds p] id := by
  have hn : Set.univ ×ˢ Set.Ioo a (a+1) ∈ nhds p :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _,hp⟩
  filter_upwards [hn] with z hz
  exact localChart_lift ell (NeZero.ne ell) a z hz.2

/-- The periodic projection's actual manifold differential has identity chart components. -/
theorem parameter_differential (p v : Plane) :
    globalCoordinates ell (parameter ell p) (mfderiv P P (parameter ell) p v) = v := by
  let a : ℝ := p.2-1/2
  have hp : p.2 ∈ Set.Ioo a (a+1) := by dsimp [a]; constructor <;> linarith
  have hpt : p ∈ (localChart ell (NeZero.ne ell) a).target := by
    rw [localChart_target]; exact ⟨Set.mem_univ _,hp⟩
  have hq : parameter ell p ∈ (localChart ell (NeZero.ne ell) a).source := by
    rw [parameter_eq_inverse_chart ell a]
    exact (localChart ell (NeZero.ne ell) a).map_target hpt
  rw [globalCoordinates_eq ell a _ hq]
  have hc := mfderiv_comp_apply_of_eq p
    ((chart_analytic ell a _ hq).mdifferentiableAt (by simp))
    (((parameter_analytic ell).mdifferentiable (by simp)) p) rfl v
  rw [mfderiv_eq_fderiv] at hc
  have hd : HasFDerivAt (fun z => localChart ell (NeZero.ne ell) a (parameter ell z))
      (ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (parameter_chart_eventually ell a p hp)
  change fderiv ℝ (fun z => localChart ell (NeZero.ne ell) a (parameter ell z)) p v =
    coordinates ell a (parameter ell p) hq (mfderiv P P (parameter ell) p v) at hc
  rw [hd.fderiv] at hc
  exact hc.symm

theorem parameter_differential_bijective (p : Plane) :
    Function.Bijective (mfderiv P P (parameter ell) p) := by
  constructor
  · intro v u h
    have hh := congrArg (globalCoordinates ell (parameter ell p)) h
    simpa only [parameter_differential] using hh
  · intro v
    refine ⟨globalCoordinates ell (parameter ell p) v,?_⟩
    apply (globalCoordinates ell (parameter ell p)).injective
    exact parameter_differential ell _ _

/-- Derived positive fiber form on the actual quotient tangent spaces.
Smooth bundle regularity and the physical length metric are separate obligations. -/
def fiberMetric (q : Space ell) (v u : TangentSpace P q) : ℝ :=
  ThinPartCollarCylinder.metric ell (cylinderHomeomorph ell (NeZero.ne ell) q).1
    (globalCoordinates ell q v) (globalCoordinates ell q u)

theorem fiberMetric_in_chart (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (v u : TangentSpace P q) :
    fiberMetric ell q v u = ThinPartCollarCylinder.metric ell
      (localChart ell (NeZero.ne ell) a q).1 (coordinates ell a q hq v) (coordinates ell a q hq u) := by
  rw [fiberMetric,globalCoordinates_eq ell a q hq,globalCoordinates_eq ell a q hq,chart_radial]

/-- Actual manifold tangent vectors recover exactly the Fermi coordinate metric. -/
theorem parameter_metric (p v u : Plane) :
    fiberMetric ell (parameter ell p) (mfderiv P P (parameter ell) p v)
      (mfderiv P P (parameter ell) p u) = ThinPartCollarCylinder.metric ell p.1 v u := by
  rw [fiberMetric,parameter_differential,parameter_differential]
  change ThinPartCollarCylinder.metric ell
    (cylinderHomeomorph ell (NeZero.ne ell) (quotientMap ell (lift ell p))).1 v u = _
  rw [cylinderHomeomorph_mk,project_lift ell (NeZero.ne ell)]
  rfl

/-- Connects the actual quotient differential to the already derived actual Fermi pullback. -/
theorem parameter_upperMetric (p v u : Plane) :
    fiberMetric ell (parameter ell p) (mfderiv P P (parameter ell) p v)
      (mfderiv P P (parameter ell) p u) =
      upperMetric (lift ell p) (fderiv ℝ (ThinPartFermi.coordinates ell) p v)
        (fderiv ℝ (ThinPartFermi.coordinates ell) p u) := by
  rw [parameter_metric,pullback_metric]

/-- The constructed fiber metric is a bilinear form on actual tangent vectors. -/
def bilinearMetric (q : Space ell) : TangentSpace P q →ₗ[ℝ] TangentSpace P q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fiberMetric ell q)
    (by intros; simp only [fiberMetric, map_add, ThinPartCollarCylinder.metric,
      Prod.fst_add, Prod.snd_add]; ring)
    (by
      intro c v u
      simp only [fiberMetric, map_smul, ThinPartCollarCylinder.metric]
      change (c*(globalCoordinates ell q v).1)*(globalCoordinates ell q u).1+
        (ell*Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) q).1)^2*
          (c*(globalCoordinates ell q v).2)*(globalCoordinates ell q u).2 =
        c*((globalCoordinates ell q v).1*(globalCoordinates ell q u).1+
          (ell*Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) q).1)^2*
            (globalCoordinates ell q v).2*(globalCoordinates ell q u).2)
      ring)
    (by intros; simp only [fiberMetric, map_add, ThinPartCollarCylinder.metric,
      Prod.fst_add, Prod.snd_add]; ring)
    (by
      intro c v u
      simp only [fiberMetric, map_smul, ThinPartCollarCylinder.metric]
      change (globalCoordinates ell q v).1*(c*(globalCoordinates ell q u).1)+
        (ell*Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) q).1)^2*
          (globalCoordinates ell q v).2*(c*(globalCoordinates ell q u).2) =
        c*((globalCoordinates ell q v).1*(globalCoordinates ell q u).1+
          (ell*Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) q).1)^2*
            (globalCoordinates ell q v).2*(globalCoordinates ell q u).2)
      ring)

theorem bilinearMetric_apply (q : Space ell) (v u : TangentSpace P q) :
    bilinearMetric ell q v u = fiberMetric ell q v u := rfl

theorem fiberMetric_symmetric (q : Space ell) (v u : TangentSpace P q) :
    fiberMetric ell q v u = fiberMetric ell q u v := by
  unfold fiberMetric ThinPartCollarCylinder.metric
  ring

theorem fiberMetric_positive (q : Space ell) (v : TangentSpace P q) (hv : v ≠ 0) :
    0 < fiberMetric ell q v v := by
  have he : ell * Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) q).1 ≠ 0 :=
    mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos _))
  have hn : globalCoordinates ell q v ≠ 0 := fun h => hv
    ((globalCoordinates ell q).injective (by simpa using h))
  have hs := sq_pos_of_ne_zero he
  change 0 < (globalCoordinates ell q v).1*(globalCoordinates ell q v).1 +
    (ell*Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) q).1)^2*
      (globalCoordinates ell q v).2*(globalCoordinates ell q v).2
  by_cases h1 : (globalCoordinates ell q v).1 = 0
  · have h2 : (globalCoordinates ell q v).2 ≠ 0 := by
      intro h2; apply hn; exact Prod.ext h1 h2
    have hpos := mul_pos hs (sq_pos_of_ne_zero h2)
    nlinarith
  · have hpos := sq_pos_of_ne_zero h1
    have hnon := mul_nonneg (le_of_lt hs) (sq_nonneg (globalCoordinates ell q v).2)
    nlinarith

/-- An actual tangent field with specified global components. -/
def field (components : Space ell → Plane) (q : Space ell) : TangentSpace P q :=
  (globalCoordinates ell q).symm (components q)

theorem field_coordinates (components : Space ell → Plane) (q : Space ell) :
    globalCoordinates ell q (field ell components q) = components q :=
  (globalCoordinates ell q).apply_symm_apply _

theorem field_metric (v u : Space ell → Plane) (q : Space ell) :
    fiberMetric ell q (field ell v q) (field ell u q) =
      ThinPartCollarCylinder.metric ell (cylinderHomeomorph ell (NeZero.ne ell) q).1 (v q) (u q) := by
  rw [fiberMetric,field_coordinates,field_coordinates]

/-- The field's local description uses the actual inverse chart tangent map. -/
theorem field_section_in_chart (a : ℝ) (components : Space ell → Plane) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    (⟨q,field ell components q⟩ : TangentBundle P (Space ell)) =
      tangentMap P P (localChart ell (NeZero.ne ell) a).symm
        (⟨localChart ell (NeZero.ne ell) a q,components q⟩ : TangentBundle P Plane) := by
  have hv : field ell components q = (coordinates ell a q hq).symm (components q) := by
    apply (coordinates ell a q hq).injective
    rw [← globalCoordinates_eq ell a q hq,field_coordinates,ContinuousLinearEquiv.apply_symm_apply]
  rw [hv]
  change (⟨q,mfderiv P P (localChart ell (NeZero.ne ell) a).symm
      (localChart ell (NeZero.ne ell) a q) (components q)⟩ : TangentBundle P (Space ell)) =
    ⟨(localChart ell (NeZero.ne ell) a).symm (localChart ell (NeZero.ne ell) a q),
      mfderiv P P (localChart ell (NeZero.ne ell) a).symm
        (localChart ell (NeZero.ne ell) a q) (components q)⟩
  rw [(localChart ell (NeZero.ne ell) a).left_inv hq]

/-- Continuity into the actual tangent bundle is derived from inverse tangent maps. -/
theorem field_section_continuous (components : Space ell → Plane) (hc : Continuous components) :
    Continuous (fun q => (⟨q,field ell components q⟩ : TangentBundle P (Space ell))) := by
  rw [continuous_iff_continuousAt]
  intro q
  let a := cut ell q
  have hq : q ∈ (localChart ell (NeZero.ne ell) a).source := cut_source ell q
  let input : Space ell → TangentBundle P Plane := fun z =>
    ⟨localChart ell (NeZero.ne ell) a z,components z⟩
  have hi : ContinuousAt input q :=
    (tangentBundleModelSpaceHomeomorph P).symm.continuous.continuousAt.comp
      (((localChart ell (NeZero.ne ell) a).continuousAt hq).prodMk hc.continuousAt)
  have ht : ContinuousAt (tangentMap P P (localChart ell (NeZero.ne ell) a).symm) (input q) :=
    (inverse_chart_analytic ell a _ ((localChart ell (NeZero.ne ell) a).map_source hq)).continuousAt_tangentMap
      (by simp : (1 : ℕ∞ω) ≤ ω)
  apply (ht.comp hi).congr_of_eventuallyEq
  filter_upwards [(localChart ell (NeZero.ne ell) a).open_source.mem_nhds hq] with z hz
  exact field_section_in_chart ell a components z hz

/-- This infinite cylinder admits a derived global continuous orthonormal frame.
No such frame on an arbitrary closed surface is asserted. -/
def radialFrame (q : Space ell) : TangentSpace P q := field ell (fun _ => (1,0)) q

def angularFrame (q : Space ell) : TangentSpace P q :=
  field ell (fun z => (0,1/(ell*Real.cosh (cylinderHomeomorph ell (NeZero.ne ell) z).1))) q

theorem radialFrame_continuous :
    Continuous (fun q => (⟨q,radialFrame ell q⟩ : TangentBundle P (Space ell))) :=
  field_section_continuous ell _ continuous_const

theorem angularFrame_continuous :
    Continuous (fun q => (⟨q,angularFrame ell q⟩ : TangentBundle P (Space ell))) := by
  apply field_section_continuous
  exact continuous_const.prodMk (continuous_const.div
    (continuous_const.mul (Real.continuous_cosh.comp
      (continuous_fst.comp (cylinderHomeomorph ell (NeZero.ne ell)).continuous)))
    (fun _ => mul_ne_zero (NeZero.ne ell) (ne_of_gt (Real.cosh_pos _))))

theorem frame_orthonormal (q : Space ell) :
    fiberMetric ell q (radialFrame ell q) (radialFrame ell q) = 1 ∧
    fiberMetric ell q (angularFrame ell q) (angularFrame ell q) = 1 ∧
    fiberMetric ell q (radialFrame ell q) (angularFrame ell q) = 0 := by
  have hn := mul_ne_zero (NeZero.ne ell)
    (ne_of_gt (Real.cosh_pos (cylinderHomeomorph ell (NeZero.ne ell) q).1))
  simp only [radialFrame,angularFrame,field_metric,ThinPartCollarCylinder.metric]
  constructor
  · norm_num
  constructor
  · field_simp [NeZero.ne ell, ne_of_gt (Real.cosh_pos (cylinderHomeomorph ell (NeZero.ne ell) q).1)]
    <;> norm_num
  · ring

/-- The literal weak radial field is now an actual quotient tangent field. -/
def trialGradient (w : ℝ) (q : Space ell) : TangentSpace P q :=
  field ell (fun z => (radialGradient ell (NeZero.ne ell) w z,0)) q

theorem trialGradient_energy (w : ℝ) (q : Space ell) :
    fiberMetric ell q (trialGradient ell w q) (trialGradient ell w q) =
      (radialGradient ell (NeZero.ne ell) w q)^2 := by
  rw [trialGradient,field_metric]
  simp only [ThinPartCollarCylinder.metric,mul_zero,add_zero,pow_two]

theorem trialGradient_energy_integrable (w : ℝ) (hell : 0 < ell) :
    Integrable (fun q => fiberMetric ell q (trialGradient ell w q) (trialGradient ell w q)) (area ell) := by
  simp_rw [trialGradient_energy]
  have h := radialGradient_memLp ell hell w
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

theorem trialGradient_energy_integral (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ q, fiberMetric ell q (trialGradient ell w q) (trialGradient ell w q) ∂area ell) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  simp_rw [trialGradient_energy]
  exact radial_energy ell hell w hw

theorem trialGradient_energy_upper (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ q, fiberMetric ell q (trialGradient ell w q) (trialGradient ell w q) ∂area ell) ≤
      ell*w*(1/2+Real.pi^2/(4*w^2)) := by
  rw [trialGradient_energy_integral ell w hell hw]
  have h := mul_le_mul_of_nonneg_left (ThinPartCollarIntegrals.energy_upper w hw) hell.le
  nlinarith [h]

/-- The checked coordinate weak identity now pairs actual quotient tangent fields.
Admission to a complete manifold H1 domain still requires the full test-field bridge. -/
theorem weak_tangent_pairing (hell : 0 < ell) (w : ℝ) (hw : 0 < w)
    (phi eta : Cylinder → ℝ) (hphi : Continuous phi)
    (hR : Continuous (ThinPartCollarCylinder.radialDerivative phi))
    (hA : Continuous (ThinPartCollarCylinder.angularDerivative eta))
    (hRC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta)))
    (hAC1 : ∀ r : ℝ, ContDiff ℝ 1 (ThinPartCollarCylinder.angularLift eta r)) :
    (∫ q, trial ell (NeZero.ne ell) w q*
      (ThinPartCollarCylinder.radialDerivative phi (cylinderHomeomorph ell (NeZero.ne ell) q)+
        Real.tanh (cylinderHomeomorph ell (NeZero.ne ell) q).1*phi (cylinderHomeomorph ell (NeZero.ne ell) q)+
        ThinPartCollarCylinder.angularDerivative eta (cylinderHomeomorph ell (NeZero.ne ell) q)) ∂area ell) =
      -(∫ q, fiberMetric ell q (trialGradient ell w q)
        (field ell (fun z => (phi (cylinderHomeomorph ell (NeZero.ne ell) z),
          eta (cylinderHomeomorph ell (NeZero.ne ell) z))) q) ∂area ell) := by
  simp only [trialGradient,field_metric,ThinPartCollarCylinder.metric,mul_zero,zero_mul,add_zero]
  exact weak_pairing ell hell w hw phi eta hphi hR hA hRC1 hAC1

end Bolza.ThinPartFermiTangent

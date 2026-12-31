/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiRiemannian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiMetricVolume
open Topology MeasureTheory Bundle
open scoped ENNReal ContDiff Manifold
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent
local notation "P" => 𝓘(ℝ, Plane)

variable (ell : ℝ) [NeZero ell]

def coordinateVector (i : Fin 2) : Plane := ![(1,0),(0,1)] i

/-- Gram matrix of the constructed model metric in the literal coordinate basis. -/
def gram (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ThinPartFermiRiemannian.modelForm ell r (coordinateVector i) (coordinateVector j)

theorem gram_eq (r : ℝ) : gram ell r = !![1,0;0,(ell*Real.cosh r)^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,coordinateVector,ThinPartFermiRiemannian.modelForm_apply,ThinPartCollarCylinder.metric]

theorem gram_det (r : ℝ) : (gram ell r).det = (ell*Real.cosh r)^2 := by
  rw [gram_eq,Matrix.det_fin_two]
  simp

/-- Actual inverse-chart coordinate vectors in the actual tangent fibers. -/
def chartVector (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (i : Fin 2) : TangentSpace P q :=
  (ThinPartFermiTangent.coordinates ell a q hq).symm (coordinateVector i)

theorem chartVector_coordinates (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (i : Fin 2) :
    globalCoordinates ell q (chartVector ell a q hq i) = coordinateVector i := by
  rw [globalCoordinates_eq ell a q hq]
  exact (ThinPartFermiTangent.coordinates ell a q hq).apply_symm_apply _

def chartGram (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ThinPartFermiRiemannian.metricMap ell q
    (chartVector ell a q hq i) (chartVector ell a q hq j)

theorem chartGram_eq (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    chartGram ell a q hq = gram ell (localChart ell (NeZero.ne ell) a q).1 := by
  ext i j
  change ThinPartFermiRiemannian.modelForm ell _
    (globalCoordinates ell q (chartVector ell a q hq i))
    (globalCoordinates ell q (chartVector ell a q hq j)) = _
  rw [chartVector_coordinates,chartVector_coordinates]
  rfl

open scoped Bundle in
theorem chartGram_inner (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) (i j : Fin 2) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    chartGram ell a q hq i j = inner ℝ (chartVector ell a q hq i) (chartVector ell a q hq j) := by
  rfl

/-- The Riemannian coordinate volume density is derived from the actual Gram determinant. -/
def density (p : Plane) : ℝ := Real.sqrt (gram ell p.1).det

theorem density_eq (hell : 0 < ell) (p : Plane) : density ell p = ell*Real.cosh p.1 := by
  rw [density,gram_det,Real.sqrt_sq (mul_nonneg hell.le (Real.cosh_pos _).le)]

theorem chart_density (a : ℝ) (q : Space ell)
    (hq : q ∈ (localChart ell (NeZero.ne ell) a).source) :
    Real.sqrt (chartGram ell a q hq).det = density ell (localChart ell (NeZero.ne ell) a q) := by
  rw [chartGram_eq]
  rfl

def coordinateVolume : Measure Plane := volume.withDensity (fun p => ENNReal.ofReal (density ell p))

theorem coordinateVolume_eq (hell : 0 < ell) : coordinateVolume ell = ThinPartFermiVolume.area ell := by
  unfold coordinateVolume ThinPartFermiVolume.area
  congr 1
  funext p
  rw [density_eq ell hell]

theorem density_transition (a b : ℝ) (p : Plane) :
    density ell (transition ell (NeZero.ne ell) a b p) = density ell p := by
  rw [transition_formula]
  rfl

/-- Actual affine overlap derivatives give precisely the Riemannian density change law. -/
theorem density_change (a b : ℝ) (p : Plane)
    (hp : (p.2 : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    density ell (transition ell (NeZero.ne ell) a b p)*
      |LinearMap.det (fderiv ℝ (transition ell (NeZero.ne ell) a b) p).toLinearMap| = density ell p := by
  rw [(transition_hasFDerivAt ell (NeZero.ne ell) a b p hp).fderiv]
  change density ell (transition ell (NeZero.ne ell) a b p)*|LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = _
  simpa only [LinearMap.det_id,abs_one,mul_one] using density_transition ell a b p

/-- Removing the endpoint is exactly removing the actual angular chart cut. -/
theorem circle_cut_preimage (a : ℝ) :
    ((↑) : ℝ → UnitAddCircle) ⁻¹' ({(a : UnitAddCircle)}ᶜ) ∩ Set.Ioc a (a+1) = Set.Ioo a (a+1) := by
  ext t
  constructor
  · rintro ⟨ht,ha,hb⟩
    refine ⟨ha,lt_of_le_of_ne hb ?_⟩
    intro he
    apply ht
    change (t : UnitAddCircle) = (a : UnitAddCircle)
    rw [he,AddCircle.coe_add]
    simp
  · intro ht
    refine ⟨?_,ht.1,ht.2.le⟩
    exact (AddCircle.openPartialHomeomorphCoe 1 a).map_source ht

theorem circle_open_measurePreserving (a : ℝ) :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Set.Ioo a (a+1)))
      (volume.restrict ({(a : UnitAddCircle)}ᶜ)) := by
  have h := (UnitAddCircle.measurePreserving_mk a).restrict_preimage
    (isClosed_singleton.isOpen_compl.measurableSet : MeasurableSet ({(a : UnitAddCircle)}ᶜ))
  rw [Measure.restrict_restrict (by measurability),circle_cut_preimage] at h
  exact h

/-- The genuine open angular chart preserves the derived Fermi coordinate measure. -/
theorem planarChart_measurePreserving (a : ℝ) :
    MeasurePreserving (planarChart a)
      ((ThinPartFermiVolume.area ell).restrict (planarChart a).source)
      ((ThinPartCollarCylinder.area ell).restrict (planarChart a).target) := by
  letI : SFinite (ThinPartFermiVolume.radialArea ell) := by
    unfold ThinPartFermiVolume.radialArea
    infer_instance
  rw [ThinPartFermiVolume.area_product,ThinPartFermiVolume.cylinder_area_product,
    planarChart_source,planarChart_target,← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_univ]
  change MeasurePreserving (Prod.map id ((↑) : ℝ → UnitAddCircle)) _ _
  exact (MeasurePreserving.id (ThinPartFermiVolume.radialArea ell)).prod (circle_open_measurePreserving a)

/-- The actual inverse quotient chart transports the derived Gram-density volume. -/
theorem chart_measurePreserving (hell : 0 < ell) (a : ℝ) :
    MeasurePreserving (localChart ell (NeZero.ne ell) a).symm
      ((coordinateVolume ell).restrict (localChart ell (NeZero.ne ell) a).target)
      ((area ell).restrict (localChart ell (NeZero.ne ell) a).source) := by
  rw [coordinateVolume_eq ell hell,localChart_target,← planarChart_source]
  have hc := (cylinderHomeomorph_measurePreserving ell hell).restrict_preimage
    (planarChart a).open_target.measurableSet
  have he : (cylinderHomeomorph ell (ne_of_gt hell)) ⁻¹' (planarChart a).target =
      (localChart ell (NeZero.ne ell) a).source := by
    ext q
    change (cylinderHomeomorph ell (ne_of_gt hell) q ∈ (planarChart a).target) ↔
      (q ∈ Set.univ ∧ cylinderHomeomorph ell (NeZero.ne ell) q ∈ (planarChart a).target)
    simp
  rw [he] at hc
  have hi := MeasurePreserving.symm (cylinderHomeomorph ell (ne_of_gt hell)).toMeasurableEquiv hc
  exact hi.comp (planarChart_measurePreserving ell a)

def chartVolume (a : ℝ) : Measure (Space ell) :=
  Measure.map (localChart ell (NeZero.ne ell) a).symm
    ((coordinateVolume ell).restrict (localChart ell (NeZero.ne ell) a).target)

theorem chartVolume_eq (hell : 0 < ell) (a : ℝ) :
    chartVolume ell a = (area ell).restrict (localChart ell (NeZero.ne ell) a).source :=
  (chart_measurePreserving ell hell a).map_eq

/-- Chart-density construction with arbitrary genuine distinct angular cuts. -/
def volumeFromCharts (a b : ℝ) : Measure (Space ell) :=
  chartVolume ell a + (chartVolume ell b).restrict ((localChart ell (NeZero.ne ell) a).sourceᶜ)

theorem volumeFromCharts_eq_area (hell : 0 < ell) (a b : ℝ)
    (hab : (a : UnitAddCircle) ≠ (b : UnitAddCircle)) : volumeFromCharts ell a b = area ell := by
  classical
  rw [volumeFromCharts,chartVolume_eq ell hell,chartVolume_eq ell hell,
    Measure.restrict_restrict (localChart ell (NeZero.ne ell) a).open_source.measurableSet.compl]
  have he : (localChart ell (NeZero.ne ell) a).sourceᶜ ∩
      (localChart ell (NeZero.ne ell) b).source = (localChart ell (NeZero.ne ell) a).sourceᶜ := by
    apply Set.inter_eq_left.mpr
    intro q hq
    have ha : (cylinderHomeomorph ell (NeZero.ne ell) q).2 = (a : UnitAddCircle) := by
      simpa only [localChart_source,Set.mem_compl_iff,Set.mem_setOf_eq,not_not] using hq
    rw [localChart_source]
    change (cylinderHomeomorph ell (NeZero.ne ell) q).2 ≠ (b : UnitAddCircle)
    rwa [ha]
  rw [he,Measure.restrict_add_restrict_compl (localChart ell (NeZero.ne ell) a).open_source.measurableSet]

/-- Global Riemannian volume, assembled from actual Gram-density charts on disjoint cells. -/
def metricVolume : Measure (Space ell) := volumeFromCharts ell 0 (1/2)

theorem metricVolume_eq_area (hell : 0 < ell) : metricVolume ell = area ell :=
  volumeFromCharts_eq_area ell hell 0 (1/2) (by simpa using Ne.symm half_ne_zero)

theorem volumeFromCharts_eq_metricVolume (hell : 0 < ell) (a b : ℝ)
    (hab : (a : UnitAddCircle) ≠ (b : UnitAddCircle)) :
    volumeFromCharts ell a b = metricVolume ell := by
  rw [volumeFromCharts_eq_area ell hell a b hab,metricVolume_eq_area ell hell]

/-- The constructed global measure has the Riemannian Gram-density law in every actual chart. -/
theorem metricVolume_chart (hell : 0 < ell) (a : ℝ) :
    (metricVolume ell).restrict (localChart ell (NeZero.ne ell) a).source =
      Measure.map (localChart ell (NeZero.ne ell) a).symm
        ((volume.withDensity (fun p => ENNReal.ofReal (Real.sqrt (gram ell p.1).det))).restrict
          (localChart ell (NeZero.ne ell) a).target) := by
  rw [metricVolume_eq_area ell hell]
  exact (chartVolume_eq ell hell a).symm

/-- Actual inverse-chart lower integral formula with its derived metric density. -/
theorem chart_lintegral (hell : 0 < ell) (a : ℝ) (f : Space ell → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in (localChart ell (NeZero.ne ell) a).source, f q ∂metricVolume ell) =
      ∫⁻ p in (localChart ell (NeZero.ne ell) a).target,
        f ((localChart ell (NeZero.ne ell) a).symm p) ∂coordinateVolume ell := by
  rw [metricVolume_eq_area ell hell]
  exact ((chart_measurePreserving ell hell a).lintegral_comp hf).symm

/-- Bochner transport uses genuine target measurability, without claiming a globally injective lift. -/
theorem chart_integral (hell : 0 < ell) (a : ℝ) (f : Space ell → ℝ)
    (hf : AEStronglyMeasurable f ((metricVolume ell).restrict (localChart ell (NeZero.ne ell) a).source)) :
    (∫ q in (localChart ell (NeZero.ne ell) a).source, f q ∂metricVolume ell) =
      ∫ p in (localChart ell (NeZero.ne ell) a).target,
        f ((localChart ell (NeZero.ne ell) a).symm p) ∂coordinateVolume ell := by
  rw [metricVolume_eq_area ell hell] at hf ⊢
  have hm := chart_measurePreserving ell hell a
  rw [← hm.map_eq] at hf ⊢
  exact integral_map hm.aemeasurable hf

open scoped Bundle in
theorem trialGradient_norm_integrable (w : ℝ) (hell : 0 < ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Integrable (fun q => ‖trialGradient ell w q‖^2) (metricVolume ell) := by
  rw [metricVolume_eq_area ell hell]
  exact ThinPartFermiRiemannian.trialGradient_norm_integrable ell w hell


open scoped Bundle in
theorem trialGradient_norm_energy (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    (∫ q, ‖trialGradient ell w q‖^2 ∂metricVolume ell) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  rw [metricVolume_eq_area ell hell]
  exact ThinPartFermiRiemannian.trialGradient_norm_energy ell w hell hw

theorem trial_mass (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ q, trial ell (NeZero.ne ell) w q^2 ∂metricVolume ell) = ell*w := by
  rw [metricVolume_eq_area ell hell]
  exact ThinPartFermiQuotient.trial_mass ell hell w hw

theorem trial_moment (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ q, trial ell (NeZero.ne ell) w q ∂metricVolume ell) =
      ∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r := by
  rw [metricVolume_eq_area ell hell]
  exact ThinPartFermiQuotient.trial_moment ell hell w hw

theorem trial_memLp (w : ℝ) (hell : 0 < ell) :
    MemLp (trial ell (NeZero.ne ell) w) 2 (metricVolume ell) := by
  rw [metricVolume_eq_area ell hell]
  exact ThinPartFermiQuotient.trial_memLp ell hell w

theorem trial_not_ae_zero (w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    ¬ trial ell (NeZero.ne ell) w =ᵐ[metricVolume ell] 0 := by
  rw [metricVolume_eq_area ell hell]
  exact ThinPartFermiQuotient.trial_not_ae_zero ell hell w hw

open scoped Bundle in
/-- Actual installed metric weak pairing, with the explicit coordinate test class retained. -/
theorem weak_inner_pairing (hell : 0 < ell) (w : ℝ) (hw : 0 < w)
    (phi eta : Cylinder → ℝ) (hphi : Continuous phi)
    (hR : Continuous (ThinPartCollarCylinder.radialDerivative phi))
    (hA : Continuous (ThinPartCollarCylinder.angularDerivative eta))
    (hRC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta)))
    (hAC1 : ∀ r : ℝ, ContDiff ℝ 1 (ThinPartCollarCylinder.angularLift eta r)) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    (∫ q, trial ell (NeZero.ne ell) w q*
      (ThinPartCollarCylinder.radialDerivative phi (cylinderHomeomorph ell (NeZero.ne ell) q)+
        Real.tanh (cylinderHomeomorph ell (NeZero.ne ell) q).1*phi (cylinderHomeomorph ell (NeZero.ne ell) q)+
        ThinPartCollarCylinder.angularDerivative eta (cylinderHomeomorph ell (NeZero.ne ell) q)) ∂metricVolume ell) =
      -(∫ q, inner ℝ (trialGradient ell w q)
        (field ell (fun z => (phi (cylinderHomeomorph ell (NeZero.ne ell) z),
          eta (cylinderHomeomorph ell (NeZero.ne ell) z))) q) ∂metricVolume ell) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [metricVolume_eq_area ell hell]
  simp_rw [ThinPartFermiRiemannian.installed_inner]
  exact weak_tangent_pairing ell hell w hw phi eta hphi hR hA hRC1 hAC1

end Bolza.ThinPartFermiMetricVolume

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiVolume
open MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal
open ThinPartFermi

/-- Actual real coordinates of an actual upper-half-plane point. -/
def realCoordinates (z : ℍ) : Plane := Complex.measurableEquivRealProd (z : ℂ)

/-- Totalized inverse used only to state transport on real ambient coordinates. -/
def fromReal (q : Plane) : ℍ := UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm q)

theorem fromReal_realCoordinates (z : ℍ) : fromReal (realCoordinates z) = z := by
  change UpperHalfPlane.ofComplex (Complex.measurableEquivRealProd.symm
    (Complex.measurableEquivRealProd (z : ℂ))) = z
  rw [Complex.measurableEquivRealProd.symm_apply_apply,UpperHalfPlane.ofComplex_apply]

theorem realCoordinates_lift (ell : ℝ) (p : Plane) :
    realCoordinates (lift ell p) = coordinates ell p := by
  apply Prod.ext <;> simp [realCoordinates,coordinates,lift_re,lift_im]

theorem fromReal_coordinates (ell : ℝ) (p : Plane) :
    fromReal (coordinates ell p) = lift ell p := by
  rw [← realCoordinates_lift,fromReal_realCoordinates]

theorem density_eq_ofReal (z : ℍ) : volumeDensity z = ENNReal.ofReal (1/z.im^2) := by
  rw [← volumeDensity_real]
  exact (ENNReal.ofReal_toReal (by simp [volumeDensity])).symm

theorem density_measurable : Measurable volumeDensity := by
  have h : volumeDensity = fun z : ℍ => ENNReal.ofReal (1/z.im^2) :=
    funext density_eq_ofReal
  rw [h]
  exact ENNReal.measurable_ofReal.comp (measurable_const.div (UpperHalfPlane.continuous_im.measurable.pow_const 2))

theorem real_image_upper : Complex.measurableEquivRealProd '' Set.range UpperHalfPlane.coe =
    {q : Plane | 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨z,⟨w,rfl⟩,rfl⟩
    exact w.im_pos
  · intro hq
    let z : ℍ := ⟨Complex.measurableEquivRealProd.symm q,hq⟩
    refine ⟨(z : ℂ),⟨z,rfl⟩,?_⟩
    exact Complex.measurableEquivRealProd.apply_symm_apply q

/-- Actual library volume, transported through the actual volume-preserving complex/real map. -/
theorem library_lintegral_real (g : Plane → ℝ≥0∞) :
    (∫⁻ z : ℍ, g (realCoordinates z)) =
      ∫⁻ q in {q : Plane | 0 < q.2}, ENNReal.ofReal (1/q.2^2)*g q := by
  let G : Plane → ℝ≥0∞ := fun q => ENNReal.ofReal (1/q.2^2)*g q
  have hc : MeasurePreserving UpperHalfPlane.coe
      ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe,by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have he := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding G (Set.range UpperHalfPlane.coe)
  rw [real_image_upper] at he
  calc
    _ = ∫⁻ z : ℍ, volumeDensity z*g (realCoordinates z)
        ∂((volume : Measure ℂ).comap UpperHalfPlane.coe) := by
      rw [library_volume]
      exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ density_measurable
        (ae_of_all _ (fun z => by simp [volumeDensity])) _
    _ = ∫⁻ z : ℂ in Set.range UpperHalfPlane.coe, G (Complex.measurableEquivRealProd z) := by
      rw [← hc.lintegral_comp_emb UpperHalfPlane.measurableEmbedding_coe]
      apply lintegral_congr
      intro z
      rw [density_eq_ofReal]
      rfl
    _ = _ := he

/-- Actual Fermi-plane area measure; positivity of ell is required for its geometric transport. -/
def area (ell : ℝ) : Measure Plane :=
  volume.withDensity (fun p => ENNReal.ofReal (ell*Real.cosh p.1))

theorem area_lintegral (ell : ℝ) (g : Plane → ℝ≥0∞) :
    (∫⁻ p, g p ∂area ell) = ∫⁻ p : Plane, ENNReal.ofReal (ell*Real.cosh p.1)*g p := by
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) g

/-- Complete lower-integral transport for the actual library hyperbolic volume. -/
theorem fermi_lintegral (ell : ℝ) (hell : 0 < ell) (f : ℍ → ℝ≥0∞) :
    (∫⁻ z : ℍ, f z) = ∫⁻ p, f (lift ell p) ∂area ell := by
  have h := library_lintegral_real (fun q => f (fromReal q))
  simp only [fromReal_realCoordinates] at h
  rw [h,coordinate_lintegral ell hell,area_lintegral]
  apply lintegral_congr
  intro p
  rw [fromReal_coordinates]

theorem lift_measurePreserving (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (lift ell) (area ell) volume := by
  refine ⟨(lift_continuous ell).measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  have he : MeasurableEmbedding (lift ell) :=
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding
  rw [he.lintegral_map]
  exact (fermi_lintegral ell hell f).symm

theorem lift_integral (ell : ℝ) (hell : 0 < ell) (f : ℍ → ℝ) :
    (∫ p, f (lift ell p) ∂area ell) = ∫ z : ℍ, f z :=
  (lift_measurePreserving ell hell).integral_comp
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding f

theorem lift_integrable_iff (ell : ℝ) (hell : 0 < ell) (f : ℍ → ℝ) :
    Integrable (fun p => f (lift ell p)) (area ell) ↔ Integrable f volume :=
  (lift_measurePreserving ell hell).integrable_comp_emb
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding

theorem lift_memLp_iff (ell : ℝ) (hell : 0 < ell) (f : ℍ → ℝ) (p : ℝ≥0∞) :
    MemLp (fun q => f (lift ell q)) p (area ell) ↔ MemLp f p volume := by
  rw [← (lift_measurePreserving ell hell).map_eq]
  exact (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff.symm

/-- Restriction is transported to the actual image, without an assumed chart-area identity. -/
theorem lift_restrict_measurePreserving (ell : ℝ) (hell : 0 < ell) (s : Set Plane) :
    MeasurePreserving (lift ell) ((area ell).restrict s)
      ((volume : Measure ℍ).restrict (lift ell '' s)) :=
  (lift_measurePreserving ell hell).restrict_image_emb
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding s

theorem lift_image_volume (ell : ℝ) (hell : 0 < ell) (s : Set Plane) :
    (volume : Measure ℍ) (lift ell '' s) = area ell s := by
  have h := (lift_measurePreserving ell hell).measure_preimage_emb
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding (lift ell '' s)
  have hi : Function.Injective (lift ell) := (homeomorph ell (ne_of_gt hell)).injective
  rw [Set.preimage_image_eq _ hi] at h
  exact h.symm

theorem lift_setIntegral (ell : ℝ) (hell : 0 < ell) (s : Set Plane) (f : ℍ → ℝ) :
    (∫ z in lift ell '' s, f z) = ∫ p in s, f (lift ell p) ∂area ell :=
  (lift_measurePreserving ell hell).setIntegral_image_emb
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding f s

theorem lift_setIntegrable_iff (ell : ℝ) (hell : 0 < ell) (s : Set Plane) (f : ℍ → ℝ) :
    IntegrableOn f (lift ell '' s) volume ↔
      IntegrableOn (fun p => f (lift ell p)) s (area ell) :=
  (lift_measurePreserving ell hell).integrableOn_image
    (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding

theorem lift_setMemLp_iff (ell : ℝ) (hell : 0 < ell) (s : Set Plane) (f : ℍ → ℝ) (p : ℝ≥0∞) :
    MemLp f p ((volume : Measure ℍ).restrict (lift ell '' s)) ↔
      MemLp (fun q => f (lift ell q)) p ((area ell).restrict s) := by
  rw [← (lift_restrict_measurePreserving ell hell s).map_eq]
  exact (homeomorph ell (ne_of_gt hell)).toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff

/-- One actual angular period of the Fermi plane. -/
def fundamental : Set Plane := Set.univ ×ˢ Set.Ioc 0 1

def projection (p : Plane) : ThinPartCollarCylinder.Cylinder := (p.1,(p.2 : UnitAddCircle))

def radialArea (ell : ℝ) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (ell*Real.cosh r))

theorem area_product (ell : ℝ) : area ell = (radialArea ell).prod volume := by
  change (volume.prod volume).withDensity (fun p : Plane => ENNReal.ofReal (ell*Real.cosh p.1)) =
    ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (ell*Real.cosh r))).prod volume
  rw [prod_withDensity_left (by fun_prop)]

theorem cylinder_area_product (ell : ℝ) :
    ThinPartCollarCylinder.area ell = (radialArea ell).prod volume := by
  change ((volume : Measure ℝ).prod (volume : Measure UnitAddCircle)).withDensity
      (fun p => ENNReal.ofReal (ell*Real.cosh p.1)) =
    ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (ell*Real.cosh r))).prod volume
  rw [prod_withDensity_left (by fun_prop)]

/-- Actual period-one projection with its derived Fermi-area preservation. -/
theorem projection_measurePreserving (ell : ℝ) :
    MeasurePreserving projection ((area ell).restrict fundamental) (ThinPartCollarCylinder.area ell) := by
  letI : SFinite (radialArea ell) := by
    unfold radialArea
    infer_instance
  rw [area_product,cylinder_area_product]
  change MeasurePreserving (Prod.map id ((↑) : ℝ → UnitAddCircle))
    (((radialArea ell).prod volume).restrict (Set.univ ×ˢ Set.Ioc 0 1))
    ((radialArea ell).prod volume)
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  simpa only [zero_add] using
    (MeasurePreserving.id (radialArea ell)).prod (UnitAddCircle.measurePreserving_mk 0)

/-- The actual hyperbolic sector representing a single period; no closed-surface quotient is claimed. -/
def sector (ell : ℝ) : Set ℍ := lift ell '' fundamental

theorem fundamental_integral (ell : ℝ) (f : ThinPartCollarCylinder.Cylinder → ℝ)
    (hf : AEStronglyMeasurable f (ThinPartCollarCylinder.area ell)) :
    (∫ p in fundamental, f (projection p) ∂area ell) =
      ∫ q, f q ∂ThinPartCollarCylinder.area ell := by
  have hm := projection_measurePreserving ell
  rw [← hm.map_eq] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

theorem fundamental_memLp (ell : ℝ) (f : ThinPartCollarCylinder.Cylinder → ℝ) (p : ℝ≥0∞)
    (hf : MemLp f p (ThinPartCollarCylinder.area ell)) :
    MemLp (fun q => f (projection q)) p ((area ell).restrict fundamental) :=
  hf.comp_measurePreserving (projection_measurePreserving ell)

/-- Literal radial test as an actual function on the upper half-plane. -/
def trial (w : ℝ) (z : ℍ) : ℝ := ThinPartCollarExtension.test w (radius z)

def radialGradient (w : ℝ) (z : ℍ) : ℝ := ThinPartCollarExtension.weakGradient w (radius z)

theorem trial_lift (ell w : ℝ) (p : Plane) :
    trial w (lift ell p) = ThinPartCollarCylinder.trial w (projection p) := by
  simp only [trial,ThinPartCollarCylinder.trial,projection,radius_lift]

theorem radialGradient_lift (ell w : ℝ) (p : Plane) :
    radialGradient w (lift ell p) = ThinPartCollarCylinder.radialGradient w (projection p) := by
  simp only [radialGradient,ThinPartCollarCylinder.radialGradient,projection,radius_lift]

theorem trial_memLp_sector (ell w : ℝ) (hell : 0 < ell) :
    MemLp (trial w) 2 ((volume : Measure ℍ).restrict (sector ell)) := by
  rw [sector,lift_setMemLp_iff ell hell]
  have h := fundamental_memLp ell _ 2 (ThinPartCollarCylinder.trial_memLp_two_area ell w hell.le)
  simpa only [trial_lift] using h

theorem radialGradient_memLp_sector (ell w : ℝ) (hell : 0 < ell) :
    MemLp (radialGradient w) 2 ((volume : Measure ℍ).restrict (sector ell)) := by
  rw [sector,lift_setMemLp_iff ell hell]
  have h := fundamental_memLp ell _ 2 (ThinPartCollarCylinder.radialGradient_memLp_two_area ell w hell.le)
  simpa only [radialGradient_lift] using h

/-- Pushforward of the proved radial weak field in actual real coordinates.
This definition alone does not assert membership in a surface H1 or strong Laplace domain. -/
def gradientField (ell w : ℝ) (z : ℍ) : Plane :=
  differential ell (inverse ell z) (radialGradient w z,0)

theorem gradientField_lift (ell w : ℝ) (hell : ell ≠ 0) (p : Plane) :
    gradientField ell w (lift ell p) =
      differential ell p (ThinPartCollarCylinder.radialGradient w (projection p),0) := by
  rw [gradientField,inverse_left ell hell,radialGradient_lift]

theorem energy_lift (ell w : ℝ) (hell : ell ≠ 0) (p : Plane) :
    upperMetric (lift ell p) (gradientField ell w (lift ell p))
      (gradientField ell w (lift ell p)) =
      ThinPartCollarCylinder.radialGradient w (projection p)^2 := by
  rw [gradientField_lift ell w hell]
  have h := pullback_metric ell p
    (ThinPartCollarCylinder.radialGradient w (projection p),0)
    (ThinPartCollarCylinder.radialGradient w (projection p),0)
  rw [actual_fderiv] at h
  rw [h]
  simp [ThinPartCollarCylinder.metric,pow_two]

theorem sector_mass (ell w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ z in sector ell, trial w z^2) = ell*w := by
  rw [sector,lift_setIntegral ell hell]
  simp_rw [trial_lift]
  have hs : AEStronglyMeasurable (fun q => ThinPartCollarCylinder.trial w q^2)
      (ThinPartCollarCylinder.area ell) := by
    have h := (ThinPartCollarCylinder.trial_memLp_two_area ell w hell.le).aestronglyMeasurable
    exact (show Continuous (fun x : ℝ => x^2) from by fun_prop).comp_aestronglyMeasurable h
  rw [fundamental_integral ell _ hs,ThinPartCollarCylinder.actual_mass ell w hell.le hw]

theorem sector_energy (ell w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ z in sector ell, upperMetric z (gradientField ell w z) (gradientField ell w z)) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  rw [sector,lift_setIntegral ell hell]
  simp_rw [energy_lift ell w (ne_of_gt hell)]
  have hs : AEStronglyMeasurable (fun q => ThinPartCollarCylinder.radialGradient w q^2)
      (ThinPartCollarCylinder.area ell) := by
    have h := (ThinPartCollarCylinder.radialGradient_memLp_two_area ell w hell.le).aestronglyMeasurable
    exact (show Continuous (fun x : ℝ => x^2) from by fun_prop).comp_aestronglyMeasurable h
  rw [fundamental_integral ell _ hs]
  simpa only [ThinPartCollarCylinder.coordinate_gradient_metric] using
    ThinPartCollarCylinder.actual_energy ell w hell.le hw

theorem sector_moment (ell w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    (∫ z in sector ell, trial w z) =
      ∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r := by
  rw [sector,lift_setIntegral ell hell]
  simp_rw [trial_lift]
  rw [fundamental_integral ell _
    (ThinPartCollarCylinder.trial_memLp_two_area ell w hell.le).aestronglyMeasurable,
    ThinPartCollarCylinder.actual_moment ell w hell.le hw]

theorem sector_not_ae_zero (ell w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    ¬ trial w =ᵐ[(volume : Measure ℍ).restrict (sector ell)] 0 := by
  intro hz
  have hzero : (∫ z in sector ell, trial w z^2) = 0 := by
    calc
      _ = ∫ z in sector ell, (0 : ℝ) := integral_congr_ae (hz.mono (fun z h => by simp [h]))
      _ = 0 := by simp
  rw [sector_mass ell w hell hw] at hzero
  exact (ne_of_gt (mul_pos hell hw)) hzero

/-- Strict collar product leaves room beyond the closed radial trial support. -/
theorem exists_larger_width (ell : ℝ) (hell : 0 ≤ ell) (hmax : ell ≤ 31/20) :
    ∃ w' : ℝ, ThinPartCollar.width < w' ∧ Real.sinh (ell/2)*Real.sinh w' < 1 := by
  have hc : Continuous (fun r : ℝ => Real.sinh (ell/2)*Real.sinh r) :=
    continuous_const.mul Real.continuous_sinh
  have ho : IsOpen {r : ℝ | Real.sinh (ell/2)*Real.sinh r < 1} :=
    isOpen_Iio.preimage hc
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp ho ThinPartCollar.width
    (ThinPartCollar.collar_product ell hell hmax)
  refine ⟨ThinPartCollar.width+eps/2,by linarith,?_⟩
  apply hball
  change dist (ThinPartCollar.width+eps/2) ThinPartCollar.width < eps
  rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith : 0 < eps/2)]
  linarith

theorem trial_support_inside_larger (w w' : ℝ) (hww' : w < w') :
    Function.support (trial w) ⊆ {z : ℍ | -w' < radius z ∧ radius z < w'} := by
  intro z hz
  have hr : radius z ∈ Set.Icc (-w) w :=
    ThinPartCollarExtension.extend_support w (ThinPartCollarIntegrals.psi w) hz
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

/-- Closure containment is stronger than nonzero-support containment and is needed for zero extension. -/
theorem radial_closed_support_inside_larger (f : ℝ → ℝ) (w w' : ℝ) (hww' : w < w') :
    closure (Function.support (fun z : ℍ => ThinPartCollarExtension.extend w f (radius z))) ⊆
      {z : ℍ | -w' < radius z ∧ radius z < w'} := by
  have hc : Continuous radius := by
    exact continuous_fst.comp (inverse_continuous 1)
  have hclosed : IsClosed {z : ℍ | radius z ∈ Set.Icc (-w) w} :=
    isClosed_Icc.preimage hc
  have hs : Function.support (fun z : ℍ => ThinPartCollarExtension.extend w f (radius z)) ⊆
      {z : ℍ | radius z ∈ Set.Icc (-w) w} := by
    intro z hz
    exact ThinPartCollarExtension.extend_support w f hz
  intro z hz
  have hr := closure_minimal hs hclosed hz
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem trial_closed_support_inside_larger (w w' : ℝ) (hww' : w < w') :
    closure (Function.support (trial w)) ⊆ {z : ℍ | -w' < radius z ∧ radius z < w'} :=
  radial_closed_support_inside_larger (ThinPartCollarIntegrals.psi w) w w' hww'

theorem radialGradient_closed_support_inside_larger (w w' : ℝ) (hww' : w < w') :
    closure (Function.support (radialGradient w)) ⊆ {z : ℍ | -w' < radius z ∧ radius z < w'} :=
  radial_closed_support_inside_larger (deriv (ThinPartCollarIntegrals.psi w)) w w' hww'

end Bolza.ThinPartFermiVolume

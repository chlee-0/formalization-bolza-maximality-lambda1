/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollarExtension
public import Bolza.DensityMass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCollarCylinder
open Real MeasureTheory intervalIntegral
open scoped ENNReal

abbrev Cylinder := ℝ × UnitAddCircle

abbrev productVolume : Measure Cylinder := volume.prod volume

def jacobian (ell : ℝ) (p : Cylinder) : ℝ := ell*Real.cosh p.1

/-- The actual coordinate Fermi area measure, before any surface embedding. -/
def area (ell : ℝ) : Measure Cylinder := DensityMass.measure productVolume (jacobian ell)

def trial (w : ℝ) (p : Cylinder) : ℝ := ThinPartCollarExtension.test w p.1

def radialGradient (w : ℝ) (p : Cylinder) : ℝ := ThinPartCollarExtension.weakGradient w p.1

def coordinateGradient (w : ℝ) (p : Cylinder) : ℝ × ℝ := (radialGradient w p,0)

def cutoff (w : ℝ) (f : Cylinder → ℝ) : Cylinder → ℝ :=
  (Set.Icc (-w) w ×ˢ Set.univ).indicator f

def radialDerivative (phi : Cylinder → ℝ) (p : Cylinder) : ℝ :=
  deriv (fun r => phi (r,p.2)) p.1

def angularLift (phi : Cylinder → ℝ) (r t : ℝ) : ℝ := phi (r,(t : UnitAddCircle))

/-- A literal representative of the angular coordinate derivative, using the actual circle. -/
def angularDerivative (phi : Cylinder → ℝ) (p : Cylinder) : ℝ :=
  AddCircle.liftIoc 1 0 (deriv (angularLift phi p.1)) p.2

/-- Coordinate metric dr²+ell²*cosh²(r)*dtheta², not an identified surface metric. -/
def metric (ell r : ℝ) (v z : ℝ × ℝ) : ℝ := v.1*z.1+(ell*Real.cosh r)^2*v.2*z.2

theorem angular_mass_one : (volume : Measure UnitAddCircle) Set.univ = 1 :=
  UnitAddCircle.measure_univ

theorem jacobian_continuous (ell : ℝ) : Continuous (jacobian ell) :=
  continuous_const.mul (Real.continuous_cosh.comp continuous_fst)

theorem jacobian_nonnegative (ell : ℝ) (hell : 0 ≤ ell) (p : Cylinder) :
    0 ≤ jacobian ell p := mul_nonneg hell (Real.cosh_pos _).le

theorem integral_area (ell : ℝ) (hell : 0 ≤ ell) (f : Cylinder → ℝ) :
    (∫ p, f p ∂area ell) = ∫ p, f p*jacobian ell p ∂productVolume := by
  rw [area,DensityMass.measure,integral_withDensity_eq_integral_toReal_smul₀
    (jacobian_continuous ell).measurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    change (ENNReal.ofReal (jacobian ell p)).toReal * f p = f p*jacobian ell p
    rw [ENNReal.toReal_ofReal (jacobian_nonnegative ell hell p)]
    ring)

theorem integrable_area_iff (ell : ℝ) (hell : 0 ≤ ell) (f : Cylinder → ℝ) :
    Integrable f (area ell) ↔ Integrable (fun p => f p*jacobian ell p) productVolume := by
  rw [area,DensityMass.measure,integrable_withDensity_iff_integrable_smul'
    (jacobian_continuous ell).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (jacobian_nonnegative ell hell _),smul_eq_mul,mul_comm]

theorem integral_radial (f : ℝ → ℝ) :
    (∫ p : Cylinder, f p.1 ∂productVolume) = ∫ r, f r := by
  rw [productVolume,integral_fun_fst]
  simp [Measure.real,angular_mass_one]

theorem integral_radial_area (ell : ℝ) (hell : 0 ≤ ell) (f : ℝ → ℝ) :
    (∫ p : Cylinder, f p.1 ∂area ell) = ∫ r, f r*(ell*Real.cosh r) := by
  rw [integral_area ell hell]
  exact integral_radial (fun r => f r*(ell*Real.cosh r))

theorem trial_continuous (w : ℝ) (hw : 0 < w) : Continuous (trial w) :=
  (ThinPartCollarExtension.test_continuous w hw).comp continuous_fst

theorem cutoff_support (w : ℝ) (f : Cylinder → ℝ) :
    Function.support (cutoff w f) ⊆ Set.Icc (-w) w ×ˢ Set.univ := by
  intro p hp
  by_contra h
  exact hp (by simp [cutoff,h])

theorem cutoff_compactSupport (w : ℝ) (f : Cylinder → ℝ) : HasCompactSupport (cutoff w f) :=
  (isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure
    (closure_minimal (cutoff_support w f) (isClosed_Icc.prod isClosed_univ))

theorem cutoff_radial (w : ℝ) (f : ℝ → ℝ) (p : Cylinder) :
    cutoff w (fun p => f p.1) p = ThinPartCollarExtension.extend w f p.1 := by
  by_cases hp : p.1 ∈ Set.Icc (-w) w <;>
    simp [cutoff,ThinPartCollarExtension.extend,Set.indicator,Set.mem_prod,hp]

theorem trial_eq_cutoff (w : ℝ) :
    trial w = cutoff w (fun p => ThinPartCollarIntegrals.psi w p.1) := by
  funext p
  exact (cutoff_radial w (ThinPartCollarIntegrals.psi w) p).symm

theorem radialGradient_eq_cutoff (w : ℝ) :
    radialGradient w = cutoff w (fun p => deriv (ThinPartCollarIntegrals.psi w) p.1) := by
  funext p
  exact (cutoff_radial w (deriv (ThinPartCollarIntegrals.psi w)) p).symm

theorem cutoff_mul (w : ℝ) (f g : Cylinder → ℝ) :
    (fun p => cutoff w f p*g p) = cutoff w (fun p => f p*g p) := by
  funext p
  by_cases hp : p ∈ Set.Icc (-w) w ×ˢ Set.univ <;> simp [cutoff,hp]

theorem cutoff_square (w : ℝ) (f : Cylinder → ℝ) :
    (fun p => cutoff w f p^2) = cutoff w (fun p => f p^2) := by
  funext p
  by_cases hp : p ∈ Set.Icc (-w) w ×ˢ Set.univ <;> simp [cutoff,hp]

theorem cutoff_integrable (w : ℝ) (f : Cylinder → ℝ) (hf : Continuous f) :
    Integrable (cutoff w f) productVolume :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).integrable_indicator
    (measurableSet_Icc.prod MeasurableSet.univ)

theorem cutoff_integrable_area (ell w : ℝ) (hell : 0 ≤ ell)
    (f : Cylinder → ℝ) (hf : Continuous f) : Integrable (cutoff w f) (area ell) := by
  rw [integrable_area_iff ell hell,cutoff_mul]
  exact cutoff_integrable w _ (hf.mul (jacobian_continuous ell))

theorem cutoff_memLp_two_area (ell w : ℝ) (hell : 0 ≤ ell)
    (f : Cylinder → ℝ) (hf : Continuous f) : MemLp (cutoff w f) 2 (area ell) := by
  apply (memLp_two_iff_integrable_sq
    (hf.measurable.indicator (measurableSet_Icc.prod MeasurableSet.univ)).aestronglyMeasurable).2
  change Integrable (fun p => cutoff w f p^2) (area ell)
  rw [cutoff_square]
  exact cutoff_integrable_area ell w hell _ (hf.pow 2)

theorem trial_memLp_two_area (ell w : ℝ) (hell : 0 ≤ ell) : MemLp (trial w) 2 (area ell) := by
  rw [trial_eq_cutoff]
  exact cutoff_memLp_two_area ell w hell _ ((ThinPartCollarExtension.psi_continuous w).comp continuous_fst)

theorem radialGradient_memLp_two_area (ell w : ℝ) (hell : 0 ≤ ell) :
    MemLp (radialGradient w) 2 (area ell) := by
  rw [radialGradient_eq_cutoff]
  exact cutoff_memLp_two_area ell w hell _ ((ThinPartCollarExtension.psiPrime_continuous w).comp continuous_fst)

theorem trial_memLp_two_product (w : ℝ) : MemLp (trial w) 2 productVolume :=
  (ThinPartCollarExtension.test_memLp_two w).comp_fst volume

theorem radialGradient_memLp_two_product (w : ℝ) : MemLp (radialGradient w) 2 productVolume :=
  (ThinPartCollarExtension.weakGradient_memLp_two w).comp_fst volume

theorem trial_compactSupport (w : ℝ) : HasCompactSupport (trial w) := by
  rw [trial_eq_cutoff]
  exact cutoff_compactSupport w _

theorem metric_positive (ell r : ℝ) (hell : 0 < ell) (v : ℝ × ℝ) (hv : v ≠ 0) :
    0 < metric ell r v v := by
  have hc : 0 < (ell*Real.cosh r)^2 := sq_pos_of_pos (mul_pos hell (Real.cosh_pos r))
  have hn : 0 ≤ v.1^2 := sq_nonneg _
  have hm : 0 ≤ v.2^2 := sq_nonneg _
  have hp : 0 ≤ (ell*Real.cosh r)^2*v.2^2 := mul_nonneg hc.le hm
  have hz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    simp only [not_or,not_not] at h
    exact hv (Prod.ext h.1 h.2)
  dsimp [metric]
  rcases hz with h | h
  · nlinarith [sq_pos_of_ne_zero h]
  · have hpos := mul_pos hc (sq_pos_of_ne_zero h)
    nlinarith

theorem coordinate_gradient_metric (ell w : ℝ) (p : Cylinder) :
    metric ell p.1 (coordinateGradient w p) (coordinateGradient w p) = radialGradient w p^2 := by
  simp [metric,coordinateGradient,pow_two]

theorem actual_mass (ell w : ℝ) (hell : 0 ≤ ell) (hw : 0 < w) :
    (∫ p, trial w p^2 ∂area ell) = ell*w := by
  change (∫ p : Cylinder, ThinPartCollarExtension.test w p.1^2 ∂area ell) = _
  rw [integral_radial_area ell hell (fun r => ThinPartCollarExtension.test w r^2)]
  exact ThinPartCollarExtension.extended_mass ell w hw

theorem actual_energy (ell w : ℝ) (hell : 0 ≤ ell) (hw : 0 < w) :
    (∫ p, metric ell p.1 (coordinateGradient w p) (coordinateGradient w p) ∂area ell) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  simp_rw [coordinate_gradient_metric]
  change (∫ p : Cylinder, ThinPartCollarExtension.weakGradient w p.1^2 ∂area ell) = _
  rw [integral_radial_area ell hell (fun r => ThinPartCollarExtension.weakGradient w r^2)]
  exact ThinPartCollarExtension.extended_energy ell w hw

theorem actual_moment (ell w : ℝ) (hell : 0 ≤ ell) (hw : 0 < w) :
    (∫ p, trial w p ∂area ell) =
      ∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r := by
  change (∫ p : Cylinder, ThinPartCollarExtension.test w p.1 ∂area ell) = _
  rw [integral_radial_area ell hell]
  exact ThinPartCollarExtension.extended_moment ell w hw

theorem angular_lift_periodic (phi : Cylinder → ℝ) (r : ℝ) :
    Function.Periodic (angularLift phi r) 1 := by
  intro t
  simp [angularLift,AddCircle.coe_add_period]

theorem angular_derivative_periodic (phi : Cylinder → ℝ) (r : ℝ) :
    Function.Periodic (deriv (angularLift phi r)) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  congr 1
  funext x
  exact angular_lift_periodic phi r x

theorem angular_derivative_at_representative (phi : Cylinder → ℝ) (r t : ℝ)
    (ht : t ∈ Set.Ioc 0 1) :
    angularDerivative phi (r,(t : UnitAddCircle)) = deriv (angularLift phi r) t := by
  exact AddCircle.liftIoc_zero_coe_apply ht

/-- The angular derivative agrees with the actual real lifted derivative at every angle,
including the chosen cut. No chart representative is silently totalized to zero. -/
theorem angular_derivative_at_coe (phi : Cylinder → ℝ) (r t : ℝ) :
    angularDerivative phi (r,(t : UnitAddCircle)) = deriv (angularLift phi r) t := by
  let s : ℝ := AddCircle.equivIoc 1 0 (t : UnitAddCircle)
  have hcoe : (s : UnitAddCircle) = (t : UnitAddCircle) := AddCircle.coe_equivIoc
  have he : (fun x => angularLift phi r (x+(s-t))) = angularLift phi r := by
    funext x
    dsimp [angularLift]
    have hc : ((x+(s-t) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      simp only [AddCircle.coe_add,AddCircle.coe_sub,hcoe,sub_self,add_zero]
    simpa only [AddCircle.coe_add,AddCircle.coe_sub] using
      congrArg (fun q : UnitAddCircle => phi (r,q)) hc
  have hd := congrArg (fun f : ℝ → ℝ => deriv f t) he
  rw [deriv_comp_add_const,show t+(s-t)=s by ring] at hd
  change deriv (angularLift phi r) s = _
  exact hd

theorem angular_derivative_continuous (phi : Cylinder → ℝ) (r : ℝ)
    (hphi : ContDiff ℝ 1 (angularLift phi r)) :
    Continuous (fun theta => angularDerivative phi (r,theta)) := by
  change Continuous (AddCircle.liftIoc 1 0 (deriv (angularLift phi r)))
  apply AddCircle.liftIoc_zero_continuous
  · simpa only [zero_add] using (angular_derivative_periodic phi r 0).symm
  · exact hphi.continuous_deriv_one.continuousOn

/-- The actual circle has no angular boundary term. -/
theorem angular_derivative_integral (phi : Cylinder → ℝ) (r : ℝ)
    (hphi : ContDiff ℝ 1 (angularLift phi r)) :
    (∫ theta : UnitAddCircle, angularDerivative phi (r,theta)) = 0 := by
  change (∫ theta : UnitAddCircle, AddCircle.liftIoc 1 0 (deriv (angularLift phi r)) theta) = 0
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1)
    (fun t _ => (hphi.differentiable (by norm_num) t).hasDerivAt)
    (hphi.continuous_deriv_one.intervalIntegrable 0 1)
  have he : angularLift phi r 1 = angularLift phi r 0 := by
    simpa only [zero_add] using angular_lift_periodic phi r 0
  simpa only [zero_add,he,sub_self] using h

/-- The actual trial's real angular lift has derivative zero everywhere. -/
theorem trial_angular_derivative (w r t : ℝ) :
    HasDerivAt (fun s : ℝ => trial w (r,(s : UnitAddCircle))) 0 t := by
  change HasDerivAt (fun _ : ℝ => ThinPartCollarExtension.test w r) 0 t
  exact hasDerivAt_const t _

/-- Full cylindrical radial weak identity. Test hypotheses describe actual derivatives and
continuity on the cylinder; no trial weak-derivative conclusion is assumed. -/
theorem radial_weak_derivative (w : ℝ) (hw : 0 < w) (phi : Cylinder → ℝ)
    (hphi : Continuous phi) (hR : Continuous (radialDerivative phi))
    (hC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta))) :
    (∫ p, trial w p*radialDerivative phi p ∂productVolume) =
      -(∫ p, radialGradient w p*phi p ∂productVolume) := by
  have hL : Integrable (fun p => trial w p*radialDerivative phi p) productVolume := by
    rw [trial_eq_cutoff,cutoff_mul]
    exact cutoff_integrable w _ (((ThinPartCollarExtension.psi_continuous w).comp continuous_fst).mul hR)
  have hG : Integrable (fun p => radialGradient w p*phi p) productVolume := by
    rw [radialGradient_eq_cutoff,cutoff_mul]
    exact cutoff_integrable w _ (((ThinPartCollarExtension.psiPrime_continuous w).comp continuous_fst).mul hphi)
  rw [integral_prod_symm _ hL,integral_prod_symm _ hG,← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun theta => ThinPartCollarExtension.weak_derivative w hw _ (hC1 theta))

/-- Actual radial chain rule for the Fermi Jacobian times an arbitrary test. -/
theorem radialDerivative_mul_jacobian (ell : ℝ) (phi : Cylinder → ℝ)
    (hC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta))) (p : Cylinder) :
    radialDerivative (fun p => phi p*jacobian ell p) p =
      radialDerivative phi p*jacobian ell p+phi p*(ell*Real.sinh p.1) := by
  change deriv (fun r => phi (r,p.2)*(ell*Real.cosh r)) p.1 = _
  exact (((hC1 p.2).differentiable (by norm_num) p.1).hasDerivAt.mul
    ((Real.hasDerivAt_cosh p.1).const_mul ell)).deriv

/-- The weighted radial weak identity is expressed using the actual Fermi area measure. -/
theorem radial_weak_derivative_area (ell w : ℝ) (hell : 0 ≤ ell) (hw : 0 < w)
    (phi : Cylinder → ℝ) (hphi : Continuous phi) (hR : Continuous (radialDerivative phi))
    (hC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta))) :
    (∫ p, trial w p*(radialDerivative phi p+Real.tanh p.1*phi p) ∂area ell) =
      -(∫ p, radialGradient w p*phi p ∂area ell) := by
  have hD : Continuous (radialDerivative (fun p => phi p*jacobian ell p)) := by
    have he : radialDerivative (fun p => phi p*jacobian ell p) =
        fun p => radialDerivative phi p*jacobian ell p+phi p*(ell*Real.sinh p.1) := by
      funext p; exact radialDerivative_mul_jacobian ell phi hC1 p
    rw [he]
    exact (hR.mul (jacobian_continuous ell)).add
      (hphi.mul (continuous_const.mul (Real.continuous_sinh.comp continuous_fst)))
  have h := radial_weak_derivative w hw (fun p => phi p*jacobian ell p)
    (hphi.mul (jacobian_continuous ell)) hD
    (fun theta => (hC1 theta).mul (contDiff_const.mul Real.contDiff_cosh))
  have hL : (fun p => trial w p*(radialDerivative phi p+Real.tanh p.1*phi p)*jacobian ell p) =
      (fun p => trial w p*radialDerivative (fun p => phi p*jacobian ell p) p) := by
    funext p
    rw [radialDerivative_mul_jacobian ell phi hC1 p]
    dsimp [jacobian]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt (Real.cosh_pos p.1)]
    <;> ring
  have hG : (fun p => radialGradient w p*phi p*jacobian ell p) =
      (fun p => radialGradient w p*(phi p*jacobian ell p)) := by
    funext p; ring
  rw [integral_area ell hell,integral_area ell hell,hL,hG]
  exact h

/-- Angular weak derivative zero, for arbitrary cylinder tests with actual C1 angular lifts. -/
theorem angular_weak_derivative (ell w : ℝ) (hell : 0 ≤ ell) (phi : Cylinder → ℝ)
    (hA : Continuous (angularDerivative phi))
    (hC1 : ∀ r : ℝ, ContDiff ℝ 1 (angularLift phi r)) :
    (∫ p, trial w p*angularDerivative phi p ∂area ell) = 0 := by
  have hI : Integrable (fun p => trial w p*angularDerivative phi p*jacobian ell p) productVolume := by
    have he : (fun p => trial w p*angularDerivative phi p*jacobian ell p) =
        (fun p => trial w p*(angularDerivative phi p*jacobian ell p)) := by
      funext p; ring
    rw [he,trial_eq_cutoff,cutoff_mul]
    exact cutoff_integrable w _ (((ThinPartCollarExtension.psi_continuous w).comp continuous_fst).mul
      (hA.mul (jacobian_continuous ell)))
  rw [integral_area ell hell,integral_prod _ hI]
  have hz (r : ℝ) : (∫ theta : UnitAddCircle,
      trial w (r,theta)*angularDerivative phi (r,theta)*jacobian ell (r,theta)) = 0 := by
    have he : (fun theta : UnitAddCircle => trial w (r,theta)*angularDerivative phi (r,theta)*jacobian ell (r,theta)) =
        (fun theta => (ThinPartCollarExtension.test w r*(ell*Real.cosh r))*angularDerivative phi (r,theta)) := by
      funext theta; dsimp [trial,jacobian]; ring
    rw [he,MeasureTheory.integral_const_mul,angular_derivative_integral phi r (hC1 r),mul_zero]
  simp_rw [hz]
  simp

theorem coordinate_gradient_pairing (ell w : ℝ) (p : Cylinder) (a b : ℝ) :
    metric ell p.1 (coordinateGradient w p) (a,b) = radialGradient w p*a := by
  simp [metric,coordinateGradient]

/-- Arbitrary radial/angular test components give the full coordinate metric weak-gradient
identity. Their regularity refers to the actual partial derivatives, not the desired identity. -/
theorem weak_gradient_pairing (ell w : ℝ) (hell : 0 ≤ ell) (hw : 0 < w)
    (phi eta : Cylinder → ℝ) (hphi : Continuous phi)
    (hR : Continuous (radialDerivative phi)) (hA : Continuous (angularDerivative eta))
    (hRC1 : ∀ theta : UnitAddCircle, ContDiff ℝ 1 (fun r => phi (r,theta)))
    (hAC1 : ∀ r : ℝ, ContDiff ℝ 1 (angularLift eta r)) :
    (∫ p, trial w p*(radialDerivative phi p+Real.tanh p.1*phi p+angularDerivative eta p) ∂area ell) =
      -(∫ p, metric ell p.1 (coordinateGradient w p) (phi p,eta p) ∂area ell) := by
  have ht : Continuous (fun p : Cylinder => Real.tanh p.1) :=
    (continuous_iff_continuousAt.mpr
      (fun r => (ThinPartCollarIntegrals.tanh_derivative r).continuousAt)).comp continuous_fst
  have hI (f : Cylinder → ℝ) (hf : Continuous f) :
      Integrable (fun p => trial w p*f p) (area ell) := by
    rw [trial_eq_cutoff,cutoff_mul]
    exact cutoff_integrable_area ell w hell _
      (((ThinPartCollarExtension.psi_continuous w).comp continuous_fst).mul hf)
  have hsplit : (fun p => trial w p*(radialDerivative phi p+Real.tanh p.1*phi p+angularDerivative eta p)) =
      (fun p => trial w p*(radialDerivative phi p+Real.tanh p.1*phi p)+trial w p*angularDerivative eta p) := by
    funext p; ring
  have hIR : Integrable (fun p => trial w p*(radialDerivative phi p+Real.tanh p.1*phi p)) (area ell) :=
    hI (fun p => radialDerivative phi p+Real.tanh p.1*phi p) (hR.add (ht.mul hphi))
  have hIA : Integrable (fun p => trial w p*angularDerivative eta p) (area ell) :=
    hI (fun p => angularDerivative eta p) hA
  rw [hsplit,MeasureTheory.integral_add hIR hIA,
    radial_weak_derivative_area ell w hell hw phi hphi hR hRC1,
    angular_weak_derivative ell w hell eta hA hAC1,add_zero]
  simp_rw [coordinate_gradient_pairing]

/-- Nonzero in actual cylindrical area L2, from its positive exact mass. -/
theorem trial_not_ae_zero (ell w : ℝ) (hell : 0 < ell) (hw : 0 < w) :
    ¬trial w =ᵐ[area ell] 0 := by
  intro h
  have hz : (∫ p, trial w p^2 ∂area ell) = 0 := by
    calc
      _ = ∫ _p : Cylinder, (0:ℝ) ∂area ell := MeasureTheory.integral_congr_ae (h.mono (fun p hp => by simp [hp]))
      _ = 0 := by simp
  rw [actual_mass ell w hell.le hw] at hz
  exact (ne_of_gt (mul_pos hell hw)) hz

/-- Actual coordinate-cylinder budgets feed the strict endpoint. The physical surface
lambda1 variational input and isometric embedding are still separate obligations. -/
theorem cylinder_rayleigh (lambda ell : ℝ) (hlambda : 0 ≤ lambda) (hell : 0 < ell)
    (hmax : ell ≤ 31/20)
    (hvar : lambda*((∫ p, trial ThinPartCollar.width p^2 ∂area ell) -
        (∫ p, trial ThinPartCollar.width p ∂area ell)^2/(4*Real.pi)) ≤
      ∫ p, metric ell p.1 (coordinateGradient ThinPartCollar.width p)
        (coordinateGradient ThinPartCollar.width p) ∂area ell) :
    0 < (∫ p, trial ThinPartCollar.width p^2 ∂area ell) -
        (∫ p, trial ThinPartCollar.width p ∂area ell)^2/(4*Real.pi) ∧
      lambda < 3823719/1000000 := by
  simp_rw [coordinate_gradient_metric] at hvar
  dsimp only [trial,radialGradient] at hvar
  rw [integral_radial_area ell hell.le (fun r => ThinPartCollarExtension.test ThinPartCollar.width r^2),
    integral_radial_area ell hell.le (ThinPartCollarExtension.test ThinPartCollar.width),
    integral_radial_area ell hell.le (fun r => ThinPartCollarExtension.weakGradient ThinPartCollar.width r^2)] at hvar
  have h := ThinPartCollarExtension.zero_extension_rayleigh lambda ell hlambda hell hmax hvar
  dsimp only [trial]
  rw [integral_radial_area ell hell.le (fun r => ThinPartCollarExtension.test ThinPartCollar.width r^2),
    integral_radial_area ell hell.le (ThinPartCollarExtension.test ThinPartCollar.width)]
  exact h

end Bolza.ThinPartCollarCylinder

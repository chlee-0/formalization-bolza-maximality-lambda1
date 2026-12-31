/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
public import Bolza.ThinPartFermiVolume
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume

open Set MeasureTheory KleinDensity
open scoped UpperHalfPlane ENNReal
open ThinPartFermi (Plane)
open ThinPartFermiVolume (realCoordinates fromReal)

private theorem realCoordinates_lift (p : Plane) (hp : 0 < d p) :
    realCoordinates (lift p hp) = coordinates p := by
  apply Prod.ext <;> simp [realCoordinates, lift_re, lift_im]

private theorem coordinates_injOn : InjOn coordinates {p : Plane | 0 < d p} := by
  intro p hp q hq he
  have h : lift p hp = lift q hq := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [lift_re] using congrArg (fun z : Plane => z.1) he
    · simpa only [lift_im] using congrArg (fun z : Plane => z.2) he
  simpa only [project_lift] using congrArg project h

theorem coordinates_image :
    coordinates '' {p : Plane | 0 < d p} = {q : Plane | 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact div_pos (Real.sqrt_pos.mpr hp) (denominator_pos p hp)
  · intro hq
    let z : ℍ := ⟨⟨q.1, q.2⟩, hq⟩
    refine ⟨project z, project_d_pos z, ?_⟩
    rw [← realCoordinates_lift (project z) (project_d_pos z), lift_project]
    exact Prod.ext rfl rfl

/-- Native hyperbolic area in the same affine Klein normalization as the
producer polygons. The integrand can be arbitrary and nonnegative. -/
theorem project_lintegral (f : Plane → ℝ≥0∞) :
    (∫⁻ z : ℍ, f (project z)) =
      ∫⁻ p in {p : Plane | 0 < d p},
        ENNReal.ofReal (1 / (d p * Real.sqrt (d p))) * f p := by
  let s : Set Plane := {p | 0 < d p}
  have hm : MeasurableSet s :=
    measurableSet_lt measurable_const (by unfold d; fun_prop)
  let g : Plane → ℝ≥0∞ := fun q => f (project (fromReal q))
  have h₁ := ThinPartFermiVolume.library_lintegral_real g
  simp only [g, ThinPartFermiVolume.fromReal_realCoordinates] at h₁
  have h₂ := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) hm
    (fun p hp => (coordinates_hasFDerivAt p hp).hasFDerivWithinAt) coordinates_injOn
    (fun q : Plane => ENNReal.ofReal (1 / q.2 ^ 2) * g q)
  rw [coordinates_image] at h₂
  refine h₁.trans (h₂.trans (setLIntegral_congr_fun hm ?_))
  intro p hp
  have hvol := pullback_volume_density p hp
  rw [ThinPartFermi.volumeDensity_real, lift_im, gram_area p hp] at hvol
  change ENNReal.ofReal |LinearMap.det (differential p).toLinearMap| *
      (ENNReal.ofReal (1 / (coordinates p).2 ^ 2) * g (coordinates p)) = _
  have he : fromReal (coordinates p) = lift p hp := by
    rw [← realCoordinates_lift p hp, ThinPartFermiVolume.fromReal_realCoordinates]
  rw [(coordinates_hasFDerivAt p hp).fderiv] at hvol
  have hg : g (coordinates p) = f p := by
    dsimp only [g]
    rw [he, project_lift]
  rw [hg, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_comm (|LinearMap.det (differential p).toLinearMap|), hvol]

/-- Hyperbolic area density in the producer's Klein disk. -/
def areaDensity (p : Plane) : ℝ := 1 / (d p * Real.sqrt (d p))

/-- Ambient measure supported on the open Klein disk. -/
def area : Measure Plane :=
  (volume.restrict {p | 0 < d p}).withDensity
    (fun p => ENNReal.ofReal (areaDensity p))

private theorem areaDensity_measurable :
    Measurable (fun p : Plane => ENNReal.ofReal (areaDensity p)) := by
  have hd : Measurable d := by unfold d; fun_prop
  have h : Measurable areaDensity :=
    measurable_const.div (hd.mul (Real.continuous_sqrt.measurable.comp hd))
  exact ENNReal.measurable_ofReal.comp h

private theorem project_measurable : Measurable project := by
  have htime : Continuous (fun z : ℍ => (HyperbolicPolygons.Coordinates.coord z).2.2) := by
    unfold HyperbolicPolygons.Coordinates.coord
    exact ((((UpperHalfPlane.continuous_re.pow 2).add
      (UpperHalfPlane.continuous_im.pow 2)).add continuous_const).div
      (continuous_const.mul UpperHalfPlane.continuous_im)
      (fun z => mul_ne_zero (by norm_num) z.im_ne_zero))
  have hx : Continuous (fun z : ℍ => (HyperbolicPolygons.Coordinates.coord z).1) :=
    UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im (fun z => z.im_ne_zero)
  have hy : Continuous (fun z : ℍ => (HyperbolicPolygons.Coordinates.coord z).2.1) := by
    unfold HyperbolicPolygons.Coordinates.coord
    exact ((((UpperHalfPlane.continuous_re.pow 2).add
      (UpperHalfPlane.continuous_im.pow 2)).sub continuous_const).div
      (continuous_const.mul UpperHalfPlane.continuous_im)
      (fun z => mul_ne_zero (by norm_num) z.im_ne_zero))
  have hn (z : ℍ) := (HyperbolicPolygons.Coordinates.coord_time_pos z).ne'
  exact ((hx.div htime hn).prodMk (hy.div htime hn)).measurable

theorem project_measurePreserving : MeasurePreserving project (volume : Measure ℍ) area := by
  refine ⟨project_measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf project_measurable, area,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      areaDensity_measurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  exact project_lintegral f

/-- Integrate over any measurable subset of the Klein disk in the
preimage on the native upper half-plane. -/
theorem project_setIntegral (s : Set Plane) (hs : MeasurableSet s)
    (hsub : s ⊆ {p : Plane | 0 < d p}) (f : Plane → ℝ) (hf : StronglyMeasurable f) :
    (∫ z in project ⁻¹' s, f (project z)) = ∫ p in s, areaDensity p * f p := by
  have h := project_measurePreserving.restrict_preimage hs
  have he : area.restrict s = (volume.restrict s).withDensity
      (fun p => ENNReal.ofReal (areaDensity p)) := by
    rw [area, restrict_withDensity hs, Measure.restrict_restrict hs,
      inter_eq_left.mpr hsub]
  rw [← integral_map_of_stronglyMeasurable project_measurable hf, h.map_eq, he,
    integral_withDensity_eq_integral_toReal_smul
      areaDensity_measurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine setIntegral_congr_fun hs ?_
  intro p hp
  have hd : 0 < d p := hsub hp
  have hp' : 0 ≤ areaDensity p :=
    div_nonneg zero_le_one (mul_nonneg hd.le (Real.sqrt_nonneg _))
  change (ENNReal.ofReal (areaDensity p)).toReal • f p = areaDensity p * f p
  rw [ENNReal.toReal_ofReal hp', smul_eq_mul]

#print axioms project_measurePreserving
#print axioms project_setIntegral
#print axioms coordinates_image
#print axioms project_lintegral

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonKleinCayley
import Bolza.KYBall.NativeKleinMetric
import Bolza.KYBall.PlanarMetricJacobian
import Bolza.ThinPartIsometryAnalytic

/-! The real differential and native area of the reflected Klein lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonReflectedDifferential

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff
open ThinPartFermi (Plane upperMetric volumeDensity volumeDensity_real)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open KleinDensity (d)
open OctagonKleinCayley (reflectedLift)
open ThinPartFermiVolume (realCoordinates)
open ThinPartFermiCovering (realTangent realTangent_apply realCoordinates_analytic)

local notation "P" => 𝓘(ℝ, Plane)
local notation "CR" => 𝓘(ℝ, ℂ)

private def swap : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def reflect : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem defect_swap (p : Plane) : d (swap p) = d p := by
  change d (p.2, p.1) = _
  unfold d
  ring

def lift (p : Plane) : ℍ := by
  classical
  exact if hp : 0 < d p then reflectedLift p hp else UpperHalfPlane.I

theorem lift_eq {p : Plane} (hp : 0 < d p) : lift p = reflectedLift p hp := by
  simp [lift, hp]

def differential (p : Plane) : Plane →L[ℝ] Plane :=
  (reflect.comp (KleinDensity.differential (swap p))).comp swap

private theorem realCoordinates_lift_eq {p : Plane} (hp : 0 < d p) :
    realCoordinates (lift p) = reflect (KleinDensity.coordinates (swap p)) := by
  rw [lift_eq hp]
  unfold reflectedLift
  apply Prod.ext
  · change (R2EOctagonBelyiSide.SectorReflection.mirror _).re = _
    rw [R2EOctagonBelyiSide.SectorReflection.mirror_re, KleinDensity.lift_re]
    rfl
  · change (R2EOctagonBelyiSide.SectorReflection.mirror _).im = _
    rw [R2EOctagonBelyiSide.SectorReflection.mirror_im] <;> rfl

theorem hasFDerivAt_lift {p : Plane} (hp : 0 < d p) :
    HasFDerivAt (realCoordinates ∘ lift) (differential p) p := by
  have hd : Continuous d := by
    unfold d
    exact (continuous_const.sub (continuous_fst.mul continuous_fst)).sub
      (continuous_snd.mul continuous_snd)
  have he : realCoordinates ∘ lift =ᶠ[𝓝 p] reflect ∘ KleinDensity.coordinates ∘ swap := by
    filter_upwards [continuousAt_const.eventually_lt hd.continuousAt hp] with q hq
    exact realCoordinates_lift_eq hq
  have hs : 0 < d (swap p) := by rwa [defect_swap]
  have hc := (KleinDensity.coordinates_hasFDerivAt (swap p) hs).comp p swap.hasFDerivAt
  exact (reflect.hasFDerivAt.comp p hc).congr_of_eventuallyEq he

theorem mdifferentiableAt_lift {p : Plane} (hp : 0 < d p) :
    MDifferentiableAt P CR lift p := by
  let X := Complex.equivRealProdCLM
  have h := X.symm.hasFDerivAt.comp p (hasFDerivAt_lift hp)
  have hc : DifferentiableAt ℝ (fun q => (lift q : ℂ)) p := by
    convert h.differentiableAt using 1
    funext q
    exact (X.symm_apply_apply (lift q : ℂ)).symm
  exact mdifferentiableAt_iff_target.mpr
    ⟨UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.continuousAt_iff.mpr
      hc.continuousAt, hc.mdifferentiableAt⟩

theorem areaDensity_eq {p : Plane} (hp : 0 < d p) :
    |(differential p).toLinearMap.det| / (lift p).im ^ 2 = KleinNativeVolume.areaDensity p := by
  have hs : 0 < d (swap p) := by rwa [defect_swap]
  have him : (lift p).im = (KleinDensity.lift (swap p) hs).im := by
    rw [lift_eq hp]
    exact R2EOctagonBelyiSide.SectorReflection.mirror_im _
  have hswap : swap.toLinearMap.det = -1 := by
    rw [PlanarMetricJacobian.det_columns]
    norm_num [swap]
  have hreflect : reflect.toLinearMap.det = -1 := by
    rw [PlanarMetricJacobian.det_columns]
    norm_num [reflect]
  have hdet : (differential p).toLinearMap.det = (KleinDensity.differential (swap p)).toLinearMap.det := by
    change ((reflect.toLinearMap.comp (KleinDensity.differential (swap p)).toLinearMap).comp
      swap.toLinearMap).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp, hreflect, hswap]
    ring
  have hbase := KleinDensity.pullback_volume_density (swap p) hs
  rw [volumeDensity_real, (KleinDensity.coordinates_hasFDerivAt (swap p) hs).fderiv,
    KleinDensity.gram_area _ hs, defect_swap] at hbase
  rw [hdet, him]
  simpa only [KleinNativeVolume.areaDensity, div_eq_mul_inv, one_mul, mul_comm] using hbase

/-- The derivative of the planar expression is the actual manifold
differential expressed in the cover's real coordinates. -/
theorem coordinate_velocity {f : Plane → ℍ} {p : Plane}
    (hf : MDifferentiableAt P CR f p) (v : Plane) :
    fderiv ℝ (realCoordinates ∘ f) p v = realTangent (f p) (mfderiv P CR f p v) := by
  have h := mfderiv_comp_apply_of_eq p
    (realCoordinates_analytic.mdifferentiable (by simp) (f p)) hf rfl v
  rw [mfderiv_eq_fderiv, ← realTangent_apply] at h
  exact h

/-- The two comparison isometries may be composed before taking the
real differential. The pulled-back hyperbolic pairing stays the same. -/
theorem pairing_after_isometry (g : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p) (v w : Plane) :
    let f : Plane → ℍ := g ∘ lift
    upperMetric (f p) (realTangent (f p) (mfderiv P CR f p v))
      (realTangent (f p) (mfderiv P CR f p w)) =
      upperMetric (lift p) (differential p v) (differential p w) := by
  dsimp only
  have hL := mdifferentiableAt_lift hp
  have hg := (ThinPartIsometryAnalytic.isometry_analytic g).mdifferentiable (by simp) (lift p)
  rw [mfderiv_comp_apply_of_eq p hg hL rfl v, mfderiv_comp_apply_of_eq p hg hL rfl w]
  simp only [Function.comp_apply]
  calc
    _ = upperMetric (lift p) (realTangent (lift p) (mfderiv P CR lift p v))
          (realTangent (lift p) (mfderiv P CR lift p w)) :=
        ThinPartIsometryAnalytic.tangent_metric g (lift p)
          (mfderiv P CR lift p v) (mfderiv P CR lift p w)
    _ = _ := by
      rw [← coordinate_velocity hL v, ← coordinate_velocity hL w, (hasFDerivAt_lift hp).fderiv]

/-- The reflected lift used on the integration triangle is the same
inverse Klein map as in the native weak-test patches, followed by reflection. -/
theorem lift_eq_reflection_upperPoint {p : Plane} (hp : 0 < d p) :
    lift p = ThinPartCayleySchwarz.reflection (NativeKleinMetric.upperPoint p) := by
  have hq : 0 < d (p.2, p.1) := by
    change 0 < d (swap p)
    rwa [defect_swap]
  have hm (z : ℍ) :
      R2EOctagonBelyiSide.SectorReflection.mirror z = ThinPartCayleySchwarz.reflection z := by
    apply UpperHalfPlane.ext
    change (R2EOctagonBelyiSide.SectorReflection.mirror z : ℂ) =
      ((UpperHalfPlane.J • z : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_J_smul]
    apply Complex.ext <;>
      simp [R2EOctagonBelyiSide.SectorReflection.mirror]
  rw [lift_eq hp]
  change R2EOctagonBelyiSide.SectorReflection.mirror (KleinDensity.lift (p.2, p.1) hq) =
    ThinPartCayleySchwarz.reflection
      (ThinPartFermi.lift 1 (Integrals.KleinFermiChart.toFermi (p.2, p.1)))
  rw [hm, Integrals.KleinFermiChart.toFermi_eq _ hq,
    ThinPartFermi.inverse_right 1 one_ne_zero]

end Bolza.KYBall.OctagonReflectedDifferential

#print axioms Bolza.KYBall.OctagonReflectedDifferential.hasFDerivAt_lift
#print axioms Bolza.KYBall.OctagonReflectedDifferential.areaDensity_eq
#print axioms Bolza.KYBall.OctagonReflectedDifferential.pairing_after_isometry

#print axioms Bolza.KYBall.OctagonReflectedDifferential.lift_eq_reflection_upperPoint

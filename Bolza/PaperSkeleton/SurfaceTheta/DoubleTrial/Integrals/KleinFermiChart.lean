/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
public import Bolza.ThinPartFermiCovering

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.KleinFermiChart

open Topology
open ThinPartFermi (Plane)

/-!
This chart transition supplies the metric coordinate change for the theta deficit.
Both charts use the same upper-half-plane metric.
For the real Fermi coordinates, Lean orders radius before
cuff arclength and uses scale parameter `1`.
`Integrals.ProducerKleinEnergy` uses this transition for the physical trial energy.
-/

/-- The ambient Fermi inverse evaluated at the real upper-half-plane Klein coordinates. -/
def toFermi (p : Plane) : Plane :=
  ThinPartFermiCovering.inverseAmbient 1
    (Complex.equivRealProdCLM.symm (KleinDensity.coordinates p))

private theorem ambient_eq_lift (p : Plane) (hp : 0 < KleinDensity.d p) :
    Complex.equivRealProdCLM.symm (KleinDensity.coordinates p) =
      (KleinDensity.lift p hp : ℂ) := by
  apply Complex.ext
  · change (Complex.equivRealProdCLM.symm (KleinDensity.coordinates p)).re =
      (KleinDensity.lift p hp).re
    simp [Complex.equivRealProdCLM_symm_apply, KleinDensity.lift_re]
  · change (Complex.equivRealProdCLM.symm (KleinDensity.coordinates p)).im =
      (KleinDensity.lift p hp).im
    simp [Complex.equivRealProdCLM_symm_apply, KleinDensity.lift_im]

theorem toFermi_eq (p : Plane) (hp : 0 < KleinDensity.d p) :
    toFermi p = ThinPartFermi.inverse 1 (KleinDensity.lift p hp) := by
  rw [toFermi, ambient_eq_lift p hp] <;> rfl

theorem differentiableAt_toFermi (p : Plane) (hp : 0 < KleinDensity.d p) :
    DifferentiableAt ℝ toFermi p := by
  let z : Plane → ℂ := Complex.equivRealProdCLM.symm ∘ KleinDensity.coordinates
  have hz : 0 < (z p).im := by
    change 0 < (Complex.equivRealProdCLM.symm (KleinDensity.coordinates p)).im
    rw [ambient_eq_lift p hp]
    exact (KleinDensity.lift p hp).im_pos
  have hdiff : DifferentiableAt ℝ z p :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.differentiableAt.comp p
      (KleinDensity.coordinates_hasFDerivAt p hp).differentiableAt
  exact ((ThinPartFermiCovering.inverseAmbient_analytic 1 (z p) hz).differentiableAt
    (by simp)).comp p hdiff

private theorem lift_toFermi (p : Plane) (hp : 0 < KleinDensity.d p) :
    ThinPartFermi.lift 1 (toFermi p) = KleinDensity.lift p hp := by
  rw [toFermi_eq p hp, ThinPartFermi.inverse_right 1 one_ne_zero]

private theorem coordinates_eventuallyEq (p : Plane) (hp : 0 < KleinDensity.d p) :
    ThinPartFermi.coordinates 1 ∘ toFermi =ᶠ[𝓝 p] KleinDensity.coordinates := by
  have hd : Continuous KleinDensity.d := by
    unfold KleinDensity.d
    exact (continuous_const.sub (continuous_fst.mul continuous_fst)).sub
      (continuous_snd.mul continuous_snd)
  have hOpen : IsOpen {q : Plane | 0 < KleinDensity.d q} := isOpen_lt continuous_const hd
  have hmem : p ∈ {q : Plane | 0 < KleinDensity.d q} := hp
  filter_upwards [hOpen.mem_nhds hmem] with q hq
  have hl := lift_toFermi q (show 0 < KleinDensity.d q from hq)
  change ThinPartFermi.coordinates 1 (toFermi q) = KleinDensity.coordinates q
  apply Prod.ext
  · simpa only [ThinPartFermi.coordinates, ThinPartFermi.lift_re, KleinDensity.lift_re]
      using congrArg UpperHalfPlane.re hl
  · simpa only [ThinPartFermi.coordinates, ThinPartFermi.lift_im, KleinDensity.lift_im]
      using congrArg UpperHalfPlane.im hl

private theorem derivative_coordinates_comp (p u : Plane) (hp : 0 < KleinDensity.d p) :
    fderiv ℝ (ThinPartFermi.coordinates 1) (toFermi p) (fderiv ℝ toFermi p u) =
      fderiv ℝ KleinDensity.coordinates p u := by
  have hchain := fderiv_comp p
    (ThinPartFermi.coordinates_hasFDerivAt 1 (toFermi p)).differentiableAt
    (differentiableAt_toFermi p hp)
  rw [(coordinates_eventuallyEq p hp).fderiv_eq (𝕜 := ℝ)] at hchain
  exact congrArg (fun L : Plane →L[ℝ] Plane => L u) hchain.symm

/-- Pull back the Fermi metric along the actual transition from the Klein disk. -/
theorem toFermi_metric (p u v : Plane) (hp : 0 < KleinDensity.d p) :
    ThinPartCollarCylinder.metric 1 (toFermi p).1
      (fderiv ℝ toFermi p u) (fderiv ℝ toFermi p v) =
      (u.1 * v.1 + u.2 * v.2) / KleinDensity.d p +
        (p.1 * u.1 + p.2 * u.2) * (p.1 * v.1 + p.2 * v.2) / (KleinDensity.d p) ^ 2 := by
  rw [← ThinPartFermi.pullback_metric 1 (toFermi p), lift_toFermi p hp,
    derivative_coordinates_comp p u hp, derivative_coordinates_comp p v hp]
  exact KleinDensity.pullback_metric p u v hp

private theorem derivative_eq_zero (p u : Plane) (hp : 0 < KleinDensity.d p)
    (hu : fderiv ℝ toFermi p u = 0) : u = 0 := by
  have hmetric := toFermi_metric p u u hp
  simp only [hu, ThinPartCollarCylinder.metric, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero] at hmetric
  have hterm : 0 ≤ (p.1 * u.1 + p.2 * u.2) * (p.1 * u.1 + p.2 * u.2) /
      (KleinDensity.d p) ^ 2 := div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hsum : u.1 * u.1 + u.2 * u.2 ≤ 0 := by
    by_contra! hpos
    have hfirst := div_pos hpos hp
    linarith
  have hx : u.1 * u.1 = 0 := by linarith [mul_self_nonneg u.1, mul_self_nonneg u.2]
  have hy : u.2 * u.2 = 0 := by linarith [mul_self_nonneg u.1, mul_self_nonneg u.2]
  exact Prod.ext (mul_self_eq_zero.mp hx) (mul_self_eq_zero.mp hy)

theorem toFermi_surjective (p : Plane) (hp : 0 < KleinDensity.d p) :
    Function.Surjective (fderiv ℝ toFermi p) := by
  change Function.Surjective (fderiv ℝ toFermi p).toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  intro u v huv
  change (fderiv ℝ toFermi p) u = (fderiv ℝ toFermi p) v at huv
  exact sub_eq_zero.mp (derivative_eq_zero p (u - v) hp (by rw [map_sub, huv, sub_self]))

/-- Projecting the Fermi lift to the Klein disk is differentiable in real coordinates. -/
theorem differentiableAt_fromFermi (q : Plane) :
    DifferentiableAt ℝ (KleinDensity.project ∘ ThinPartFermi.lift 1) q := by
  let x := ThinPartFermi.x 1
  let y := ThinPartFermi.y 1
  let sqNorm := fun s : Plane => x s ^ 2 + y s ^ 2
  let denom := fun s : Plane => 2 * y s
  let time := fun s : Plane => (sqNorm s + 1) / denom s
  have hf := (ThinPartFermi.coordinates_hasFDerivAt 1 q).differentiableAt
  have hx : DifferentiableAt ℝ x q := hf.fst
  have hy : DifferentiableAt ℝ y q := hf.snd
  have hyPos : 0 < y q := ThinPartFermi.y_positive 1 q
  have hdenomPos : 0 < denom q := mul_pos (by norm_num) hyPos
  have htimePos : 0 < time q := by
    simpa only [HyperbolicPolygons.Coordinates.coord, ThinPartFermi.lift_re,
      ThinPartFermi.lift_im, time, sqNorm, denom, x, y] using
      HyperbolicPolygons.Coordinates.coord_time_pos (ThinPartFermi.lift 1 q)
  have hs : DifferentiableAt ℝ sqNorm q := (hx.pow 2).add (hy.pow 2)
  have hd : DifferentiableAt ℝ denom q := hy.const_mul 2
  have hplus : DifferentiableAt ℝ (fun s => sqNorm s + 1) q :=
    hs.add (differentiableAt_const (1 : ℝ))
  have hminus : DifferentiableAt ℝ (fun s => sqNorm s - 1) q :=
    hs.sub (differentiableAt_const (1 : ℝ))
  have hdenomInv : DifferentiableAt ℝ (fun s => (denom s)⁻¹) q :=
    hd.inv hdenomPos.ne'
  have ht : DifferentiableAt ℝ time q := by
    simp only [time, div_eq_mul_inv]
    exact hplus.fun_mul hdenomInv
  have he : KleinDensity.project ∘ ThinPartFermi.lift 1 =
      (fun s : Plane => ((x s / y s) / time s, ((sqNorm s - 1) / denom s) / time s)) := by
    funext s
    simp only [Function.comp_apply, KleinDensity.project, HyperbolicPolygons.Coordinates.coord,
      ThinPartFermi.lift_re, ThinPartFermi.lift_im, time, sqNorm, denom, x, y]
  rw [he]
  have hyInv : DifferentiableAt ℝ (fun s => (y s)⁻¹) q := hy.inv hyPos.ne'
  have htimeInv : DifferentiableAt ℝ (fun s => (time s)⁻¹) q := ht.inv htimePos.ne'
  simp only [div_eq_mul_inv]
  exact ((hx.fun_mul hyInv).fun_mul htimeInv).prodMk
    ((hminus.fun_mul hdenomInv).fun_mul htimeInv)

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.KleinFermiChart

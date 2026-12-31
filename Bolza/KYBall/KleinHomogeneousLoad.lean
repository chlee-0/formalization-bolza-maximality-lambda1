/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonLoad
import Bolza.KYBall.OctagonTrialAxis

/-! The Klein Laplacian from the degree-zero lift to the Lorentz cone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinHomogeneousLoad

open Filter
open scoped ContDiff Topology
open ThinPartFermi (Plane)
open ThinPartConformalLaplacian (flatLaplacian)
open KleinTrialLaplacian (euler laplacian laplacian_eq)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

abbrev Cone := ℝ × Plane

def dehom (s : Cone) : Plane := s.1⁻¹ • s.2

def lorentz (s : Cone) : ℝ := s.1 ^ 2 - s.2.1 ^ 2 - s.2.2 ^ 2

def second (F : Cone → ℝ) (s v : Cone) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ F q v) s v

def wave (F : Cone → ℝ) (s : Cone) : ℝ :=
  second F s (1, 0) - second F s (0, (1, 0)) - second F s (0, (0, 1))

private theorem inv_time_derivative {s : Cone} (hs : s.1 ≠ 0) :
    HasFDerivAt (fun q : Cone => q.1⁻¹)
      (-(s.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ Plane) s := by
  exact (hasDerivAt_inv hs).comp_hasFDerivAt s (hasFDerivAt_fst (𝕜 := ℝ) (p := s))

private theorem dehom_smooth {s : Cone} (hs : s.1 ≠ 0) : ContDiffAt ℝ 2 dehom s :=
  (contDiff_fst.contDiffAt.inv hs).smul contDiff_snd.contDiffAt

private theorem dehom_derivative {s : Cone} (hs : s.1 ≠ 0) (v : Cone) :
    fderiv ℝ dehom s v = (-(s.1 ^ 2)⁻¹ * v.1) • s.2 + s.1⁻¹ • v.2 := by
  have h := (inv_time_derivative hs).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := s))
  change HasFDerivAt dehom _ s at h
  rw [h.fderiv]
  simp only [IsAddApply.add_apply, IsSMulApply.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] <;> exact add_comm _ _

private theorem time_derivative {f : Plane → ℝ} {s : Cone}
    (hs : s.1 ≠ 0) (hf : DifferentiableAt ℝ f (dehom s)) :
    fderiv ℝ (f ∘ dehom) s (1, 0) = -s.1⁻¹ * euler f (dehom s) := by
  rw [fderiv_comp s hf ((dehom_smooth hs).differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply, dehom_derivative hs]
  simp only [mul_one, smul_zero, add_zero, euler, dehom,
    map_smul, smul_eq_mul, ← inv_pow]
  ring

private theorem space_derivative {f : Plane → ℝ} {s : Cone} (v : Plane)
    (hs : s.1 ≠ 0) (hf : DifferentiableAt ℝ f (dehom s)) :
    fderiv ℝ (f ∘ dehom) s (0, v) = s.1⁻¹ * fderiv ℝ f (dehom s) v := by
  rw [fderiv_comp s hf ((dehom_smooth hs).differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply, dehom_derivative hs]
  simp

private theorem time_second {f : Plane → ℝ} {s : Cone}
    (hs : s.1 ≠ 0) (hf : ContDiffAt ℝ 2 f (dehom s)) :
    second (f ∘ dehom) s (1, 0) = (s.1 ^ 2)⁻¹ *
      (euler (euler f) (dehom s) + euler f (dehom s)) := by
  have hD := (dehom_smooth hs).differentiableAt (by norm_num)
  have he : ContDiffAt ℝ 1 (euler f) (dehom s) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_id
  have he' := he.differentiableAt one_ne_zero
  have hn : ∀ᶠ q in 𝓝 s, q.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hs
  have hG : (fun q => fderiv ℝ (f ∘ dehom) q (1, 0)) =ᶠ[𝓝 s]
      fun q => -(q.1)⁻¹ * ((euler f) ∘ dehom) q := by
    filter_upwards [hn, hD.continuousAt.eventually (hf.eventually (by norm_num))] with q hq hF
    exact time_derivative hq (hF.differentiableAt (by norm_num))
  have hprod := ((inv_time_derivative hs).neg.mul (he'.comp s hD).hasFDerivAt).fderiv
  change fderiv ℝ (fun q : Cone => -(q.1)⁻¹ * (euler f ∘ dehom) q) s = _ at hprod
  rw [second, hG.fderiv_eq, hprod]
  simp only [IsAddApply.add_apply, IsSMulApply.smul_apply,
    IsNegApply.neg_apply, ContinuousLinearMap.coe_fst', Function.comp_apply, Pi.neg_apply, neg_neg, smul_eq_mul, mul_one]
  rw [time_derivative hs he']
  simp only [← inv_pow]
  ring

private theorem space_second {f : Plane → ℝ} {s : Cone} (v : Plane)
    (hs : s.1 ≠ 0) (hf : ContDiffAt ℝ 2 f (dehom s)) :
    second (f ∘ dehom) s (0, v) = (s.1 ^ 2)⁻¹ *
      fderiv ℝ (fun p => fderiv ℝ f p v) (dehom s) v := by
  have hD := (dehom_smooth hs).differentiableAt (by norm_num)
  let P := fun p => fderiv ℝ f p v
  have hP : DifferentiableAt ℝ P (dehom s) :=
    ((hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hn : ∀ᶠ q in 𝓝 s, q.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hs
  have hG : (fun q => fderiv ℝ (f ∘ dehom) q (0, v)) =ᶠ[𝓝 s]
      fun q => q.1⁻¹ * (P ∘ dehom) q := by
    filter_upwards [hn, hD.continuousAt.eventually (hf.eventually (by norm_num))] with q hq hF
    exact space_derivative v hq (hF.differentiableAt (by norm_num))
  have hprod := ((inv_time_derivative hs).mul (hP.comp s hD).hasFDerivAt).fderiv
  change fderiv ℝ (fun q : Cone => q.1⁻¹ * (P ∘ dehom) q) s = _ at hprod
  rw [second, hG.fderiv_eq, hprod]
  simp only [IsAddApply.add_apply, IsSMulApply.smul_apply,
    ContinuousLinearMap.coe_fst', Function.comp_apply,
    smul_eq_mul, mul_zero, add_zero, zero_add]
  rw [space_derivative v hs hP]
  simp only [P, ← inv_pow]
  ring

/-- On a degree-zero lift, the wave operator multiplied by the Lorentz
quadratic form equals the nonnegative Klein Laplacian. -/
theorem laplacian_eq_lorentz_wave {f : Plane → ℝ} {s : Cone}
    (hs : s.1 ≠ 0) (hp : 0 < d (dehom s)) (hf : ContDiffAt ℝ 2 f (dehom s)) :
    laplacian f (dehom s) = lorentz s * wave (f ∘ dehom) s := by
  rw [laplacian_eq hp hf, wave, time_second hs hf, space_second _ hs hf, space_second _ hs hf]
  simp only [lorentz, flatLaplacian, d, dehom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [hs] <;> ring

open OctagonTrialColumns (swapZX swapXY swapDenominator swapDenominator_pos swapZX_defect
  swapXY_defect upsilon)
open KleinOctagonSquare (chi)
open ContinuousLinearMap

private def tAxis : Cone := (1, 0)
private def xAxis : Cone := (0, (1, 0))
private def yAxis : Cone := (0, (0, 1))

private def xCoord : Cone →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ Plane)
private def yCoord : Cone →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ Plane)

private def zx : Cone →L[ℝ] Cone :=
  ((fst ℝ ℝ Plane) - upsilon • xCoord).prod
    ((upsilon • fst ℝ ℝ Plane - xCoord).prod (chi • yCoord))

private def xy : Cone →L[ℝ] Cone :=
  (fst ℝ ℝ Plane).prod (((Real.sqrt 2)⁻¹ • (xCoord + yCoord)).prod
    ((Real.sqrt 2)⁻¹ • (xCoord - yCoord)))

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))

private theorem upsilon_sq : upsilon ^ 2 = 1 - chi ^ 2 := by
  unfold upsilon
  apply Real.sq_sqrt
  have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hle := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 2 by norm_num)
  unfold chi
  nlinarith

private theorem zx_coords (s : Cone) :
    zx s = (s.1 - upsilon * s.2.1, upsilon * s.1 - s.2.1, chi * s.2.2) := rfl

private theorem xy_coords (s : Cone) :
    xy s = (s.1, (Real.sqrt 2)⁻¹ * (s.2.1 + s.2.2),
      (Real.sqrt 2)⁻¹ * (s.2.1 - s.2.2)) := rfl

private theorem lorentz_zx (s : Cone) : lorentz (zx s) = chi ^ 2 * lorentz s := by
  simp only [zx_coords, lorentz]
  linear_combination (s.2.1 ^ 2 - s.1 ^ 2) * upsilon_sq

private theorem lorentz_xy (s : Cone) : lorentz (xy s) = lorentz s := by
  simp only [xy_coords, lorentz, mul_pow, inv_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  ring

private theorem second_linear {F : Cone → ℝ} (T : Cone →L[ℝ] Cone) {s : Cone}
    (hF : ContDiffAt ℝ 2 F (T s)) (v : Cone) :
    second (F ∘ T) s v = second F (T s) (T v) := by
  have h : (fun q => fderiv ℝ (F ∘ T) q v) =ᶠ[𝓝 s]
      (fun q => fderiv ℝ F q (T v)) ∘ T := by
    filter_upwards [T.continuous.continuousAt.eventually (hF.eventually (by norm_num))]
      with q hq
    rw [fderiv_comp q (hq.differentiableAt (by norm_num)) T.differentiableAt,
      T.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply] <;> rfl
  have hP : DifferentiableAt ℝ (fun q => fderiv ℝ F q (T v)) (T s) :=
    ((hF.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  rw [second, h.fderiv_eq, fderiv_comp s hP T.differentiableAt, T.hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply] <;> rfl

private theorem second_bilin {F : Cone → ℝ} {s : Cone} (hf : ContDiffAt ℝ 2 F s) (v : Cone) :
    second F s v = fderiv ℝ (fderiv ℝ F) s v v := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [second, fderiv_clm_apply hD (differentiableAt_const v)]
  simp

private theorem wave_zx {F : Cone → ℝ} {s : Cone} (hf : ContDiffAt ℝ 2 F (zx s)) :
    wave (F ∘ zx) s = chi ^ 2 * wave F (zx s) := by
  change second (F ∘ zx) s tAxis - second (F ∘ zx) s xAxis - second (F ∘ zx) s yAxis =
    chi ^ 2 * (second F (zx s) tAxis - second F (zx s) xAxis - second F (zx s) yAxis)
  have ht : zx tAxis = tAxis + upsilon • xAxis := by ext <;> simp [zx_coords, tAxis, xAxis]
  have hx : zx xAxis = -(upsilon • tAxis + xAxis) := by ext <;> simp [zx_coords, tAxis, xAxis]
  have hy : zx yAxis = chi • yAxis := by ext <;> simp [zx_coords, yAxis]
  simp only [second_linear zx hf, second_bilin hf, ht, hx, hy, map_add, map_neg, map_smul,
    IsAddApply.add_apply, IsNegApply.neg_apply, IsSMulApply.smul_apply,
    smul_eq_mul]
  ring_nf
  linear_combination
    (fderiv ℝ (fderiv ℝ F) (zx s) xAxis xAxis -
      fderiv ℝ (fderiv ℝ F) (zx s) tAxis tAxis) * upsilon_sq

private theorem wave_xy {F : Cone → ℝ} {s : Cone} (hf : ContDiffAt ℝ 2 F (xy s)) :
    wave (F ∘ xy) s = wave F (xy s) := by
  change second (F ∘ xy) s tAxis - second (F ∘ xy) s xAxis - second (F ∘ xy) s yAxis =
    second F (xy s) tAxis - second F (xy s) xAxis - second F (xy s) yAxis
  have ht : xy tAxis = tAxis := by ext <;> simp [xy_coords, tAxis]
  have hx : xy xAxis = (Real.sqrt 2)⁻¹ • (xAxis + yAxis) := by
    ext <;> simp [xy_coords, xAxis, yAxis]
  have hy : xy yAxis = (Real.sqrt 2)⁻¹ • (xAxis - yAxis) := by
    ext <;> simp [xy_coords, xAxis, yAxis]
  simp only [second_linear xy hf, second_bilin hf, ht, hx, hy, map_add, map_sub, map_smul,
    IsAddApply.add_apply, IsSubApply.sub_apply, IsSMulApply.smul_apply,
    smul_eq_mul]
  ring_nf
  simp only [inv_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)] <;> ring

private theorem wave_congr {F H : Cone → ℝ} {s : Cone} (h : F =ᶠ[𝓝 s] H) :
    wave F s = wave H s := by
  have he (v : Cone) : second F s v = second H s v := by
    have hs : (fun q => fderiv ℝ F q v) =ᶠ[𝓝 s] (fun q => fderiv ℝ H q v) := by
      filter_upwards [h.eventuallyEq_nhds] with q hq
      exact congrArg (fun L : Cone →L[ℝ] ℝ => L v) hq.fderiv_eq
    exact congrArg (fun L : Cone →L[ℝ] ℝ => L v) hs.fderiv_eq
  simp only [wave, he]

private theorem dehom_zx {s : Cone} (hs : s.1 ≠ 0) (ht : (zx s).1 ≠ 0) :
    dehom (zx s) = swapZX (dehom s) := by
  rw [zx_coords] at ht
  simp only [dehom, zx_coords, swapZX, swapDenominator, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hL : 1 - upsilon * (s.1⁻¹ * s.2.1) ≠ 0 := by
    convert div_ne_zero ht hs using 1
    field_simp [hs] <;> ring
  change s.1 - upsilon * s.2.1 ≠ 0 at ht
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hs, ht, hL] <;> ring

private theorem dehom_xy (s : Cone) : dehom (xy s) = swapXY (dehom s) := by
  simp only [dehom, xy_coords, swapXY, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem plane_section (p : Plane) : dehom (1, p) = p := by simp [dehom]

/-- The projective Lorentz reflection gives the load in the X column. -/
theorem laplacian_swapZX {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f (swapZX p)) :
    laplacian (f ∘ swapZX) p = laplacian f (swapZX p) := by
  let s : Cone := (1, p)
  have hs : s.1 ≠ 0 := one_ne_zero
  have ht : (zx s).1 ≠ 0 := by
    rw [zx_coords]
    simpa only [s, swapDenominator] using (swapDenominator_pos hp).ne'
  have hLens := (dehom_zx hs ht).trans (congrArg swapZX (plane_section p))
  have hswap : ContDiffAt ℝ 2 swapZX p := by
    have hL : ContDiffAt ℝ 2 swapDenominator p := by unfold swapDenominator; fun_prop
    exact ((contDiffAt_const.sub contDiff_fst.contDiffAt).div hL
      (swapDenominator_pos hp).ne').prodMk
        ((contDiffAt_const.mul contDiff_snd.contDiffAt).div hL (swapDenominator_pos hp).ne')
  have hpos : 0 < d (swapZX p) := by
    rw [swapZX_defect (swapDenominator_pos hp).ne']
    exact div_pos (mul_pos (sq_pos_of_pos chi_pos) hp) (sq_pos_of_pos (swapDenominator_pos hp))
  have hf' : ContDiffAt ℝ 2 (f ∘ dehom) (zx s) :=
    (show ContDiffAt ℝ 2 f (dehom (zx s)) from hLens.symm ▸ hf).comp _ (dehom_smooth ht)
  have hG : ((f ∘ swapZX) ∘ dehom) =ᶠ[𝓝 s] ((f ∘ dehom) ∘ zx) := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hs,
      (continuous_fst.comp zx.continuous).continuousAt.eventually_ne ht] with q hq hq'
    exact congrArg f (dehom_zx hq hq').symm
  calc
    laplacian (f ∘ swapZX) p = lorentz s * wave ((f ∘ swapZX) ∘ dehom) s := by
      simpa only [s, plane_section] using laplacian_eq_lorentz_wave hs
        (show 0 < d (dehom s) by simpa only [s, plane_section] using hp)
        (show ContDiffAt ℝ 2 (f ∘ swapZX) (dehom s) by
          simpa only [s, plane_section] using hf.comp p hswap)
    _ = lorentz (zx s) * wave (f ∘ dehom) (zx s) := by
      rw [wave_congr hG, wave_zx hf', lorentz_zx]
      ring
    _ = laplacian f (swapZX p) := by
      have hp' : 0 < d (dehom (zx s)) := hLens.symm ▸ hpos
      have hF : ContDiffAt ℝ 2 f (dehom (zx s)) := hLens.symm ▸ hf
      rw [← laplacian_eq_lorentz_wave ht hp' hF, hLens]

/-- The orthogonal reflection exchanges the two off-axis trial loads. -/
theorem laplacian_swapXY {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f (swapXY p)) :
    laplacian (f ∘ swapXY) p = laplacian f (swapXY p) := by
  let s : Cone := (1, p)
  have hs : s.1 ≠ 0 := one_ne_zero
  have ht : (xy s).1 ≠ 0 := hs
  have he := (dehom_xy s).trans (congrArg swapXY (plane_section p))
  have hswap : ContDiffAt ℝ 2 swapXY p := by unfold swapXY; fun_prop
  have hf' : ContDiffAt ℝ 2 (f ∘ dehom) (xy s) :=
    (show ContDiffAt ℝ 2 f (dehom (xy s)) from he.symm ▸ hf).comp _ (dehom_smooth ht)
  have hG : ((f ∘ swapXY) ∘ dehom) = ((f ∘ dehom) ∘ xy) := by
    funext q
    exact congrArg f (dehom_xy q).symm
  calc
    laplacian (f ∘ swapXY) p = lorentz s * wave ((f ∘ swapXY) ∘ dehom) s := by
      simpa only [s, plane_section] using laplacian_eq_lorentz_wave hs
        (show 0 < d (dehom s) by simpa only [s, plane_section] using hp)
        (show ContDiffAt ℝ 2 (f ∘ swapXY) (dehom s) by
          simpa only [s, plane_section] using hf.comp p hswap)
    _ = lorentz (xy s) * wave (f ∘ dehom) (xy s) := by rw [hG, wave_xy hf', lorentz_xy]
    _ = laplacian f (swapXY p) := by
      have hp' : 0 < d (dehom (xy s)) := by rwa [he, swapXY_defect]
      have hF : ContDiffAt ℝ 2 f (dehom (xy s)) := he.symm ▸ hf
      rw [← laplacian_eq_lorentz_wave ht hp' hF, he]

open OctagonTrialBoundary (axisReflection)
open OctagonTrialAxis (reflectedColumn)

private def reflectY : Cone →L[ℝ] Cone :=
  (fst ℝ ℝ Plane).prod (xCoord.prod (-yCoord))

private theorem reflectY_coords (s : Cone) : reflectY s = (s.1, s.2.1, -s.2.2) := rfl

private theorem dehom_reflectY (s : Cone) : dehom (reflectY s) = axisReflection (dehom s) := by
  rw [reflectY_coords]
  apply Prod.ext <;> simp only [dehom, axisReflection, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_neg]

private theorem wave_reflectY {F : Cone → ℝ} {s : Cone} (hf : ContDiffAt ℝ 2 F (reflectY s)) :
    wave (F ∘ reflectY) s = wave F (reflectY s) := by
  change second (F ∘ reflectY) s tAxis - second (F ∘ reflectY) s xAxis - second (F ∘ reflectY) s yAxis =
    second F (reflectY s) tAxis - second F (reflectY s) xAxis - second F (reflectY s) yAxis
  have ht : reflectY tAxis = tAxis := by ext <;> simp [reflectY_coords, tAxis]
  have hx : reflectY xAxis = xAxis := by ext <;> simp [reflectY_coords, xAxis]
  have hy : reflectY yAxis = -yAxis := by ext <;> simp [reflectY_coords, yAxis]
  simp only [second_linear reflectY hf, second_bilin hf, ht, hx, hy, map_neg,
    IsNegApply.neg_apply, neg_neg]

/-- Reflection in the imaginary axis preserves the nonnegative Klein Laplacian. -/
theorem laplacian_axisReflection {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f (axisReflection p)) :
    laplacian (f ∘ axisReflection) p = laplacian f (axisReflection p) := by
  let s : Cone := (1, p)
  have hs : s.1 ≠ 0 := one_ne_zero
  have ht : (reflectY s).1 ≠ 0 := hs
  have he := (dehom_reflectY s).trans (congrArg axisReflection (plane_section p))
  have hAxis : ContDiffAt ℝ 2 axisReflection p := by unfold axisReflection; fun_prop
  have hf' : ContDiffAt ℝ 2 (f ∘ dehom) (reflectY s) :=
    (show ContDiffAt ℝ 2 f (dehom (reflectY s)) from he.symm ▸ hf).comp _ (dehom_smooth ht)
  have hG : ((f ∘ axisReflection) ∘ dehom) = ((f ∘ dehom) ∘ reflectY) :=
    funext fun q => congrArg f (dehom_reflectY q).symm
  have hL : lorentz (reflectY s) = lorentz s := by
    simp only [lorentz, reflectY_coords, neg_sq]
  have hd : d (axisReflection p) = d p := by simp [d, axisReflection]
  calc
    laplacian (f ∘ axisReflection) p = lorentz s * wave ((f ∘ axisReflection) ∘ dehom) s := by
      simpa only [s, plane_section] using laplacian_eq_lorentz_wave hs
        (show 0 < d (dehom s) by simpa only [s, plane_section] using hp)
        (show ContDiffAt ℝ 2 (f ∘ axisReflection) (dehom s) by
          simpa only [s, plane_section] using hf.comp p hAxis)
    _ = lorentz (reflectY s) * wave (f ∘ dehom) (reflectY s) := by rw [hG, wave_reflectY hf', hL]
    _ = laplacian f (axisReflection p) := by
      have hp' : 0 < d (dehom (reflectY s)) := by rwa [he, hd]
      have hF : ContDiffAt ℝ 2 f (dehom (reflectY s)) := he.symm ▸ hf
      rw [← laplacian_eq_lorentz_wave ht hp' hF, he]

theorem laplacian_neg {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f p) :
    laplacian (fun z => -f z) p = -laplacian f p := by
  let s : Cone := (1, p)
  have hs : s.1 ≠ 0 := one_ne_zero
  have hd : 0 < d (dehom s) := by simpa only [s, plane_section] using hp
  have hF : ContDiffAt ℝ 2 f (dehom s) := by simpa only [s, plane_section] using hf
  have hNeg (v : Cone) :
      second ((fun z => -f z) ∘ dehom) s v = -second (f ∘ dehom) s v := by
    let u : Cone → ℝ := f ∘ dehom
    change second (-u) s v = -second u s v
    have he : (fun q => fderiv ℝ (-u) q v) = -(fun q => fderiv ℝ u q v) := by
      funext q
      rw [fderiv_neg]
      rfl
    unfold second
    rw [he, fderiv_neg]
    rfl
  rw [← plane_section p, laplacian_eq_lorentz_wave hs hd hF.neg,
    laplacian_eq_lorentz_wave hs hd hF]
  simp only [wave, hNeg]
  ring

/-- The folded load of the literal columns has the same sign as the
reflected trial on the open axis branch. -/
theorem laplacian_reflectedColumn (i : Fin 3) {p : Plane} (hp : 0 < d p) :
    laplacian (reflectedColumn i) p =
      if i = 1 then -laplacian (fun z => OctagonTrialColumns.column z i) (axisReflection p)
      else laplacian (fun z => OctagonTrialColumns.column z i) (axisReflection p) := by
  let f : Plane → ℝ := fun z => OctagonTrialColumns.column z i
  have hp' : 0 < d (axisReflection p) := by simpa [d, axisReflection] using hp
  have hBranch : ContDiffAt ℝ 2 f (axisReflection p) := OctagonTrialColumns.column_contDiffAt hp' i
  have hAxis : ContDiffAt ℝ 2 axisReflection p := by unfold axisReflection; fun_prop
  by_cases hi : i = 1
  · have he : reflectedColumn i = (fun z => -(f ∘ axisReflection) z) := by
      funext z
      simp [reflectedColumn, hi, f]
    rw [he, if_pos hi, laplacian_neg hp (hBranch.comp p hAxis), laplacian_axisReflection hp hBranch]
  · have he : reflectedColumn i = f ∘ axisReflection := by
      funext z
      simp [reflectedColumn, hi, f]
    rw [he, if_neg hi, laplacian_axisReflection hp hBranch]

/-- The input of the vertex trial for each literal column (X, Y, Z). -/
def columnPoint (i : Fin 3) (p : Plane) : Plane :=
  (![swapZX p, swapZX (swapXY p), p] : Fin 3 → Plane) i

theorem column_value (p : Plane) (i : Fin 3) :
    OctagonTrialColumns.column p i = OctagonTrialColumns.trialZ (columnPoint i p) := by
  fin_cases i <;> rfl

private theorem swapZX_preserves_disk {p : Plane} (hp : 0 < d p) :
    0 < d (swapZX p) := by
  have h := swapDenominator_pos hp
  rw [swapZX_defect h.ne']
  exact div_pos (mul_pos (sq_pos_of_pos chi_pos) hp) (sq_pos_of_pos h)

theorem columnPoint_disk {p : Plane} (hp : 0 < d p) (i : Fin 3) :
    0 < d (columnPoint i p) := by
  have hy : 0 < d (swapXY p) := by rwa [swapXY_defect]
  fin_cases i
  · exact swapZX_preserves_disk hp
  · exact swapZX_preserves_disk hy
  · exact hp

set_option maxRecDepth 4096 in
/-- Each column load is the same vertex load evaluated at its own marked point. -/
theorem column_laplacian {p : Plane} (hp : 0 < d p) (i : Fin 3) :
    laplacian (fun q => OctagonTrialColumns.column q i) p =
      laplacian OctagonTrialColumns.trialZ (columnPoint i p) := by
  have hy : 0 < d (swapXY p) := by rwa [swapXY_defect]
  have hz {q : Plane} (hq : 0 < d q) : ContDiffAt ℝ 2 OctagonTrialColumns.trialZ q := by
    change ContDiffAt ℝ 2 (fun x => OctagonTrialColumns.column x 2) q
    exact OctagonTrialColumns.column_contDiffAt hq 2
  fin_cases i
  · change laplacian (OctagonTrialColumns.trialZ ∘ swapZX) p =
      laplacian OctagonTrialColumns.trialZ (swapZX p)
    exact laplacian_swapZX hp (hz (swapZX_preserves_disk hp))
  · change laplacian ((OctagonTrialColumns.trialZ ∘ swapZX) ∘ swapXY) p =
      laplacian OctagonTrialColumns.trialZ (swapZX (swapXY p))
    have hx : ContDiffAt ℝ 2 (OctagonTrialColumns.trialZ ∘ swapZX) (swapXY p) := by
      change ContDiffAt ℝ 2 (fun x => OctagonTrialColumns.column x 0) (swapXY p)
      exact OctagonTrialColumns.column_contDiffAt hy 0
    exact (laplacian_swapXY hp hx).trans (laplacian_swapZX hy (hz (swapZX_preserves_disk hy)))
  · rfl

/-- The vertex formula for the shifted load applies to all three columns. -/
theorem column_shifted_load {p : Plane} (hp : 0 < d p) (i : Fin 3) (z : ℝ) :
    laplacian (fun q => OctagonTrialColumns.column q i) p -
      z * OctagonTrialColumns.column p i =
      KleinTrialWeight.weight (3 / 4) (columnPoint i p) *
        KleinOctagonLoad.shiftedVertexLoad z (columnPoint i p) := by
  rw [column_laplacian hp i, column_value]
  exact KleinOctagonLoad.shifted_trialZ (columnPoint_disk hp i) z

end Bolza.KYBall.KleinHomogeneousLoad

#print axioms Bolza.KYBall.KleinHomogeneousLoad.laplacian_eq_lorentz_wave
#print axioms Bolza.KYBall.KleinHomogeneousLoad.laplacian_swapZX
#print axioms Bolza.KYBall.KleinHomogeneousLoad.laplacian_swapXY
#print axioms Bolza.KYBall.KleinHomogeneousLoad.column_shifted_load

#print axioms Bolza.KYBall.KleinHomogeneousLoad.laplacian_axisReflection
#print axioms Bolza.KYBall.KleinHomogeneousLoad.laplacian_neg
#print axioms Bolza.KYBall.KleinHomogeneousLoad.laplacian_reflectedColumn

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonSquare
import Bolza.KYBall.OctagonResidualTrialRegularity
import Bolza.KYBall.OctagonTrialCoordinates

/-! The three degree-52 columns in the vertex-axis Klein chart of the
integration triangle. The connections to marked native lifts are separate. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonTrialColumns

open Filter Set Topology
open scoped ContDiff
open KleinOctagonSquare (chi triangle point point_bijOn)
open OctagonResidualTrial (radiusSq value polynomial)
open OctagonTrialCoordinates (sideCoordinates radiusSq_sideCoordinates value_sideCoordinates)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

local notation "Plane" => ThinPartFermi.Plane

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))

private theorem chi_lt_half : chi < 1 / 2 := by
  have h : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold chi
  linarith only [h]

def upsilon : ℝ := Real.sqrt (1 - chi ^ 2)

private theorem upsilon_radicand_pos : 0 < 1 - chi ^ 2 := by
  have h : chi < 1 := chi_lt_half.trans (by norm_num)
  have hsq : chi ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ chi_pos.le (by norm_num : (0 : ℝ) ≤ 1)).mpr h
  simpa only [one_pow, sub_pos] using hsq

private theorem upsilon_sq : upsilon ^ 2 = 1 - chi ^ 2 := by
  exact Real.sq_sqrt upsilon_radicand_pos.le

private theorem upsilon_pos : 0 < upsilon := by
  exact Real.sqrt_pos.mpr upsilon_radicand_pos

def swapDenominator (p : Plane) : ℝ := 1 - upsilon * p.1

/-- The closed formula for exchanging the Z and X charts. -/
def swapZX (p : Plane) : Plane :=
  ((upsilon - p.1) / swapDenominator p, chi * p.2 / swapDenominator p)

/-- The linear exchange of the X and Y charts in the vertex-axis frame. -/
def swapXY (p : Plane) : Plane :=
  ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)

theorem swapDenominator_pos {p : Plane} (hp : 0 < d p) :
    0 < swapDenominator p := by
  have hU : upsilon < 1 := by
    apply (sq_lt_sq₀ upsilon_pos.le (by norm_num)).mp
    rw [upsilon_sq]
    have h := sq_pos_of_pos chi_pos
    nlinarith only [h]
  have hx : p.1 < 1 := by
    by_contra! hx
    have hxSq : 1 ≤ p.1 ^ 2 := one_le_pow₀ hx
    simp only [d, ← pow_two] at hp
    nlinarith only [hxSq, hp, sq_nonneg p.2]
  have hprod : upsilon * p.1 < upsilon := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx upsilon_pos
  exact sub_pos.mpr (hprod.trans hU)

theorem swapZX_defect {p : Plane} (h : swapDenominator p ≠ 0) :
    d (swapZX p) = chi ^ 2 * d p / (swapDenominator p) ^ 2 := by
  have hnum : swapDenominator p ^ 2 - (upsilon - p.1) ^ 2 - (chi * p.2) ^ 2 =
      chi ^ 2 * d p := by
    unfold swapDenominator d
    linear_combination (p.1 ^ 2 - 1) * upsilon_sq
  change 1 - ((upsilon - p.1) / swapDenominator p) *
      ((upsilon - p.1) / swapDenominator p) -
        (chi * p.2 / swapDenominator p) * (chi * p.2 / swapDenominator p) = _
  simp only [← pow_two, div_pow]
  field_simp [h] <;> linear_combination hnum

theorem swapZX_involutive_on_disk {p : Plane} (hp : 0 < d p) :
    swapZX (swapZX p) = p := by
  let L := swapDenominator p
  have hL : 0 < L := swapDenominator_pos hp
  have hχ : chi ^ 2 ≠ 0 := pow_ne_zero 2 chi_pos.ne'
  have hL' : swapDenominator (swapZX p) = chi ^ 2 / L := by
    change 1 - upsilon * ((upsilon - p.1) / L) = chi ^ 2 / L
    field_simp [hL.ne']
    dsimp [L, swapDenominator]
    linear_combination -upsilon_sq
  have hnum : upsilon - (upsilon - p.1) / L = chi ^ 2 * p.1 / L := by
    field_simp [hL.ne']
    dsimp [L, swapDenominator]
    linear_combination -p.1 * upsilon_sq
  apply Prod.ext
  · change (upsilon - (upsilon - p.1) / L) / swapDenominator (swapZX p) = p.1
    rw [hnum, hL']
    apply (div_eq_iff (div_ne_zero hχ hL.ne')).mpr
    ring
  · change chi * (chi * p.2 / L) / swapDenominator (swapZX p) = p.2
    rw [hL']
    apply (div_eq_iff (div_ne_zero hχ hL.ne')).mpr
    ring

theorem swapXY_defect (p : Plane) : d (swapXY p) = d p := by
  have ha := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [swapXY, d, ← pow_two, div_pow, ha]
  ring

theorem swapXY_involutive (p : Plane) : swapXY (swapXY p) = p := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  apply Prod.ext
  · change (((p.1 + p.2) / Real.sqrt 2 + (p.1 - p.2) / Real.sqrt 2) / Real.sqrt 2) = p.1
    rw [← add_div, div_div, ← pow_two, hs]
    ring
  · change (((p.1 + p.2) / Real.sqrt 2 - (p.1 - p.2) / Real.sqrt 2) / Real.sqrt 2) = p.2
    rw [← sub_div, div_div, ← pow_two, hs]
    ring

private theorem swapZX_disk {p : Plane} (hp : 0 < d p) : 0 < d (swapZX p) := by
  have h := (swapDenominator_pos hp).ne'
  rw [swapZX_defect h]
  exact div_pos (mul_pos (sq_pos_of_pos chi_pos) hp) (sq_pos_of_ne_zero h)

private def homZX (t : ℝ × Plane) : ℝ × Plane :=
  (t.1 - upsilon * t.2.1, upsilon * t.1 - t.2.1, chi * t.2.2)

private def homXY (t : ℝ × Plane) : ℝ × Plane :=
  (t.1, (t.2.1 + t.2.2) / Real.sqrt 2, (t.2.1 - t.2.2) / Real.sqrt 2)

private def dehom (t : ℝ × Plane) : Plane := (t.2.1 / t.1, t.2.2 / t.1)

private theorem homZX_ne {t : ℝ × Plane} (ht : t.1 ≠ 0) (hd : 0 < d (dehom t)) :
    (homZX t).1 ≠ 0 := by
  have h : swapDenominator (dehom t) = (homZX t).1 / t.1 := by
    unfold swapDenominator dehom homZX
    dsimp only
    field_simp [ht]
  intro hz
  have hpos := swapDenominator_pos hd
  rw [h, hz, zero_div] at hpos
  exact (lt_irrefl 0) hpos

private theorem dehom_homZX {t : ℝ × Plane} (ht : t.1 ≠ 0) (hd : 0 < d (dehom t)) :
    dehom (homZX t) = swapZX (dehom t) := by
  have h := homZX_ne ht hd
  have hD := (swapDenominator_pos hd).ne'
  simp only [homZX] at h
  simp only [swapDenominator, dehom] at hD
  apply Prod.ext <;> simp only [dehom, homZX, swapZX, swapDenominator] <;>
    field_simp [ht, h, hD] <;> ring

private theorem dehom_homXY {t : ℝ × Plane} (ht : t.1 ≠ 0) :
    dehom (homXY t) = swapXY (dehom t) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply Prod.ext <;> simp only [dehom, homXY, swapXY] <;> field_simp [ht, hs] <;> ring

private theorem hom_braid (t : ℝ × Plane) :
    homZX (homXY (homZX t)) = (chi * (homXY (homZX (homXY t))).1,
      chi * (homXY (homZX (homXY t))).2.1, chi * (homXY (homZX (homXY t))).2.2) := by
  let h : ℝ := 1 / Real.sqrt 2
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : chi ^ 2 + 2 * chi = 1 := by
    unfold chi
    linear_combination hs2
  have hU : upsilon ^ 2 = 2 * chi := by
    rw [upsilon_sq]
    linarith only [hc]
  have hh : 2 * h = 1 + chi := by
    dsimp [h, chi]
    field_simp [hs]
    nlinarith only [hs2]
  have hh2 : h ^ 2 = 1 / 2 := by
    dsimp only [h]
    rw [div_pow, one_pow, hs2]
  have hsum : h + chi * h = 1 := by
    linear_combination (1 + chi) / 2 * hh + hc / 2
  have h00 : 1 - h * upsilon ^ 2 = chi := by
    rw [hU]
    linear_combination -2 * hsum + hh
  have h11 : h - upsilon ^ 2 = chi * h ^ 2 * (chi - 1) := by
    rw [hU, hh2]
    linear_combination (hh - hc) / 2
  have h12 : h * chi = chi * h ^ 2 * (1 + chi) := by
    rw [hh2]
    linear_combination chi / 2 * hh
  have h22 : -h * chi ^ 2 = chi * h ^ 2 * (chi - 1) := by
    rw [hh2]
    linear_combination -chi ^ 2 / 2 * hh - chi / 2 * hc
  have hmul (x : ℝ) : x / Real.sqrt 2 = h * x := by
    dsimp only [h]
    rw [div_mul_eq_mul_div, one_mul]
  apply Prod.ext
  · simp only [homZX, homXY, hmul]
    linear_combination t.1 * h00 + upsilon * t.2.1 * hsum
  · apply Prod.ext
    · simp only [homZX, homXY, hmul]
      linear_combination -upsilon * t.1 * hsum + t.2.1 * h11 - t.2.2 * h12
    · simp only [homZX, homXY, hmul]
      linear_combination -t.2.1 * h12 + t.2.2 * h22

/-- The two chamber reflections obey the braid relation throughout the Klein disk. -/
theorem swapZX_swapXY_braid {p : Plane} (hp : 0 < d p) :
    swapZX (swapXY (swapZX p)) = swapXY (swapZX (swapXY p)) := by
  let t : ℝ × Plane := (1, p)
  have ht : t.1 ≠ 0 := one_ne_zero
  have htP : dehom t = p := by simp [t, dehom]
  have htD : 0 < d (dehom t) := by rwa [htP]
  have hS := homZX_ne ht htD
  have hRS : (homXY (homZX t)).1 ≠ 0 := hS
  have hR : (homXY t).1 ≠ 0 := ht
  have hR_D : 0 < d (dehom (homXY t)) := by
    rw [dehom_homXY ht, swapXY_defect, htP]
    exact hp
  have hRS_D : 0 < d (dehom (homXY (homZX t))) := by
    rw [dehom_homXY hS, swapXY_defect, dehom_homZX ht htD, htP]
    exact swapZX_disk hp
  have hSR := homZX_ne hR hR_D
  have h := congrArg dehom (hom_braid t)
  have he (s : ℝ × Plane) : dehom (chi * s.1, chi * s.2.1, chi * s.2.2) = dehom s := by
    apply Prod.ext <;> simp only [dehom, mul_div_mul_left _ _ chi_pos.ne']
  rw [he, dehom_homZX hRS hRS_D, dehom_homXY hS, dehom_homZX ht htD,
    dehom_homXY hSR, dehom_homZX hR hR_D, dehom_homXY ht, htP] at h
  exact h

theorem triangle_defect {p : Plane} (hp : p ∈ triangle) : 0 < d p := by
  have hxs : p.1 ^ 2 < chi := by
    rw [← Real.sq_sqrt chi_pos.le]
    exact (sq_lt_sq₀ hp.1.le (Real.sqrt_nonneg _)).mpr hp.2.1
  have hx : p.1 < 1 := by
    have hc : Real.sqrt chi < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by
      nlinarith only [chi_lt_half])
    exact hp.2.1.trans hc
  have hy : p.2 < chi :=
    hp.2.2.2.trans (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx chi_pos)
  have hys : p.2 ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hp.2.2.1.le (by norm_num)).mpr (hy.trans chi_lt_half)
  simp only [d, ← pow_two]
  nlinarith only [hxs, hys, chi_lt_half]

/-- The unnormalized Z trial in its vertex-axis frame. -/
def trialZ (p : Plane) : ℝ :=
  value (sideCoordinates p.1 p.2).1 (sideCoordinates p.1 p.2).2

theorem trialZ_eq_polynomial (p : Plane) :
    trialZ p = (1 - (p.1 ^ 2 + p.2 ^ 2)) ^ (3 / 4 : ℝ) *
      polynomial (Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2))
        ((p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) ^ 2 / 4) :=
  value_sideCoordinates p.1 p.2

theorem trialZ_swapXY (p : Plane) : trialZ (swapXY p) = trialZ p := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs4 : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hs]
    norm_num
  have hRad : (swapXY p).1 ^ 2 + (swapXY p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    simp only [swapXY, div_pow, hs]
    ring
  have hAng : (swapXY p).1 ^ 4 - 6 * (swapXY p).1 ^ 2 * (swapXY p).2 ^ 2 + (swapXY p).2 ^ 4 =
      -(p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) := by
    simp only [swapXY, div_pow, hs, hs4]
    ring
  rw [trialZ_eq_polynomial, trialZ_eq_polynomial, hRad, hAng, neg_sq]

/-- Column order (X,Y,Z), as in the signed-alpha square integrand. -/
def column (p : Plane) : Fin 3 → ℝ :=
  ![trialZ (swapZX p), trialZ (swapZX (swapXY p)), trialZ p]

theorem column_swapZX {p : Plane} (hp : 0 < d p) :
    column (swapZX p) = ![column p 2, column p 1, column p 0] := by
  have hY : trialZ (swapZX (swapXY (swapZX p))) = trialZ (swapZX (swapXY p)) := by
    rw [swapZX_swapXY_braid hp, trialZ_swapXY]
  simp [column, swapZX_involutive_on_disk hp, hY]

theorem column_swapXY (p : Plane) : column (swapXY p) = ![column p 1, column p 0, column p 2] := by
  simp [column, swapXY_involutive, trialZ_swapXY]

/-- The permuted branches agree to first order throughout the disk,
including the points on the closed integration triangle. -/
theorem column_swapZX_fderiv {p : Plane} (hp : 0 < d p) (i : Fin 3) :
    fderiv ℝ (fun q => column (swapZX q) i) p =
      fderiv ℝ (fun q => (![column q 2, column q 1, column q 0] : Fin 3 → ℝ) i) p := by
  have hd : Continuous d := by unfold d; fun_prop
  have hOpen : IsOpen {q : Plane | 0 < d q} := isOpen_lt continuous_const hd
  have h : (fun q => column (swapZX q) i) =ᶠ[𝓝 p]
      (fun q => (![column q 2, column q 1, column q 0] : Fin 3 → ℝ) i) := by
    filter_upwards [hOpen.mem_nhds hp] with q hq
    exact congrFun (column_swapZX hq) i
  exact h.fderiv_eq

theorem column_swapXY_fderiv (p : Plane) (i : Fin 3) :
    fderiv ℝ (fun q => column (swapXY q) i) p =
      fderiv ℝ (fun q => (![column q 1, column q 0, column q 2] : Fin 3 → ℝ) i) p := by
  exact congrArg (fun f : Plane → ℝ => fderiv ℝ f p) (funext fun q => congrFun (column_swapXY q) i)

def squareColumn (q : Plane) : Fin 3 → ℝ := column (point q)

private theorem trialZ_contDiffAt {p : Plane} (hp : 0 < d p) :
    ContDiffAt ℝ 2 trialZ p := by
  have hlin : ContDiffAt ℝ 2 (fun x : Plane => sideCoordinates x.1 x.2) p := by
    unfold sideCoordinates
    fun_prop
  have hdefect : 0 < 1 - radiusSq (sideCoordinates p.1 p.2).1
        (sideCoordinates p.1 p.2).2 / Real.sqrt 2 := by
    rw [radiusSq_sideCoordinates, mul_comm (Real.sqrt 2),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
    simp only [d, ← pow_two] at hp
    linarith only [hp]
  have hvalue : ContDiffAt ℝ 2 (fun x : Plane => value x.1 x.2) (sideCoordinates p.1 p.2) :=
    OctagonResidualTrialRegularity.value_contDiffAt _ hdefect
  change ContDiffAt ℝ 2 ((fun x : Plane => value x.1 x.2) ∘
    (fun x : Plane => sideCoordinates x.1 x.2)) p
  exact ContDiffAt.comp p hvalue hlin

private theorem swapZX_contDiffAt {p : Plane} (hp : 0 < d p) :
    ContDiffAt ℝ 2 swapZX p := by
  have hZ : ContDiffAt ℝ 2 swapDenominator p := by unfold swapDenominator; fun_prop
  have hX : ContDiffAt ℝ 2 (fun q : Plane => upsilon - q.1) p := by fun_prop
  have hY : ContDiffAt ℝ 2 (fun q : Plane => chi * q.2) p := by fun_prop
  have h := (swapDenominator_pos hp).ne'
  exact (hX.div hZ h).prodMk (hY.div hZ h)

private theorem trialX_contDiffAt {p : Plane} (hp : 0 < d p) :
    ContDiffAt ℝ 2 (trialZ ∘ swapZX) p := by
  have h := (swapDenominator_pos hp).ne'
  have hd : 0 < d (swapZX p) := by
    rw [swapZX_defect h]
    exact div_pos (mul_pos (sq_pos_of_pos chi_pos) hp) (sq_pos_of_ne_zero h)
  exact (trialZ_contDiffAt hd).comp p (swapZX_contDiffAt hp)

theorem column_contDiffAt {p : Plane} (hp : 0 < d p) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun x : Plane => column x i) p := by
  fin_cases i
  · exact trialX_contDiffAt hp
  · have hR : ContDiffAt ℝ 2 swapXY p := by unfold swapXY; fun_prop
    have hd : 0 < d (swapXY p) := by rwa [swapXY_defect]
    exact (trialX_contDiffAt hd).comp p hR
  · exact trialZ_contDiffAt hp

theorem squareColumn_contDiffOn (i : Fin 3) :
    ContDiffOn ℝ 2 (fun q : Plane => squareColumn q i) TrialCertificate.SquareChart.square := by
  intro q hq
  have hP : ContDiffAt ℝ 2 point q := by unfold point; fun_prop
  have h := column_contDiffAt (triangle_defect (point_bijOn.mapsTo hq)) i
  exact (h.comp q hP).contDiffWithinAt

end Bolza.KYBall.OctagonTrialColumns

#print axioms Bolza.KYBall.OctagonTrialColumns.swapZX_defect
#print axioms Bolza.KYBall.OctagonTrialColumns.swapZX_involutive_on_disk
#print axioms Bolza.KYBall.OctagonTrialColumns.swapXY_defect
#print axioms Bolza.KYBall.OctagonTrialColumns.trialZ_eq_polynomial
#print axioms Bolza.KYBall.OctagonTrialColumns.swapZX_swapXY_braid
#print axioms Bolza.KYBall.OctagonTrialColumns.column_swapZX
#print axioms Bolza.KYBall.OctagonTrialColumns.column_swapXY
#print axioms Bolza.KYBall.OctagonTrialColumns.column_swapZX_fderiv
#print axioms Bolza.KYBall.OctagonTrialColumns.column_swapXY_fderiv
#print axioms Bolza.KYBall.OctagonTrialColumns.squareColumn_contDiffOn

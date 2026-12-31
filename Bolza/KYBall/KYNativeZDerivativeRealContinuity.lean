/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeChart
import Bolza.KYBall.KYNativeZDensityContinuity
import Bolza.KYBall.KYNativeZDerivativeTrace

/-! Joint real-square continuity of the four derivative rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeRealContinuity

open Complex Set
open scoped ComplexConjugate BigOperators
open OctagonResidualTrial (coefficients)
open ThinPartFermi (Plane)
open KYNativeZDerivativeRows KYNativeZDerivativeChart
open KYNativeZMassComplexTrial (radial klein angle polynomialC)
open KYNativeZEllipseDisk (root diskC branchC)
open KYNativeZChart (disk branch)
open KYNativeZEllipseDensity (densityC density_real)
open KYNativeZEllipseTrace (disk_real disk_partner branch_real)
open Bolza.Ac0060KyNineIntegrands (fieldFactor)
open private translate turn from Bolza.KYBall.KYNativeZMassSum
open private translate_in_disk from Bolza.KYBall.KYNativeZMassComplex
open KYNativeZMassComplex (turn_partner turnPartner)
open KYInverseSchwarzRows (lowerEuler)
open private branch_continuous lower_continuous from Bolza.KYBall.KYNativeZDensityContinuity
open private branch_partner from Bolza.KYBall.KYNativeZEllipseDensity

local notation "unitSquare" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

private structure ContinuousColumn (g : Plane → Column) (p : Plane) : Prop where
  square : ContinuousAt (fun u => (g u).square) p
  squares : ContinuousAt (fun u => (g u).squares) p
  value : ContinuousAt (fun u => (g u).value) p
  values : ContinuousAt (fun u => (g u).values) p
  gradient : ContinuousAt (fun u => (g u).gradient) p

set_option maxHeartbeats 1800000 in
private theorem polynomial_values_cont {S W : Plane → ℂ} {p : Plane}
    (hs : ContinuousAt S p) (hw : ContinuousAt W p) :
    ContinuousAt (fun u => polynomialC (S u) (W u)) p ∧
      ContinuousAt (fun u => polynomialS (S u) (W u)) p ∧
      ContinuousAt (fun u => polynomialW (S u) (W u)) p := by
  have hs' : ContinuousAt (fun u => S u - 3 / 5) p :=
    hs.sub continuousAt_const
  have finiteSum (n : ℕ) (F : ℕ → Plane → ℂ) (hF : ∀ i, ContinuousAt (F i) p) :
      ContinuousAt (fun u => ∑ i ∈ Finset.range n, F i u) p := by
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : Plane => (0 : ℂ)) p)
    | succ n ih =>
      have h : ContinuousAt (fun u => (∑ i ∈ Finset.range n, F i u) + F n u) p :=
        ih.add (hF n)
      simpa only [Finset.sum_range_succ] using h
  have hTable : ContinuousAt (fun u => tableC (S u) (W u)) p := by
    unfold tableC
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (continuousAt_const.mul (hs'.pow i)).mul (hw.pow j)
  have hTableS : ContinuousAt (fun u => tableS (S u) (W u)) p := by
    unfold tableS
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (continuousAt_const.mul (continuousAt_const.mul (hs'.pow (i - 1)))).mul (hw.pow j)
  have hTableW : ContinuousAt (fun u => tableW (S u) (W u)) p := by
    unfold tableW
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (continuousAt_const.mul (hs'.pow i)).mul (continuousAt_const.mul (hw.pow (j - 1)))
  have h2 : ContinuousAt (fun u => 2 - S u) p := continuousAt_const.sub hs
  have h4 : ContinuousAt (fun u => 4 - 3 * S u) p :=
    continuousAt_const.sub (continuousAt_const.mul hs)
  have hSide : ContinuousAt (fun u => (1 - S u) * (2 - S u) ^ 2 + W u) p :=
    ((continuousAt_const.sub hs).mul (h2.pow 2)).add hw
  exact ⟨(hSide.div_const (4000000000 : ℂ)).mul hTable,
    ((hSide.mul hTableS).sub ((h2.mul h4).mul hTable)).div_const _,
    ((hSide.mul hTableW).add hTable).div_const _⟩

private theorem derivative_expression_cont
    {r k l a P Ps Pw : Plane → ℂ} {p : Plane}
    (hr : ContinuousAt r p) (hk : ContinuousAt k p) (hl : ContinuousAt l p)
    (ha : ContinuousAt a p) (hP : ContinuousAt P p)
    (hPs : ContinuousAt Ps p) (hPw : ContinuousAt Pw p) (hDen : 1 + r p ≠ 0) :
    ContinuousAt (fun u =>
      let A := 2 * (Real.sqrt 2 : ℂ) * r u ^ 2 * Ps u - 3 / 2 * P u
      let B := r u ^ 2 * a u * Pw u / 2
      l u * (r u * A - 4 * a u * B / (1 + r u)) + 4 * B * k u ^ 3) p := by
  have hA : ContinuousAt (fun u => 2 * (Real.sqrt 2 : ℂ) * r u ^ 2 * Ps u - 3 / 2 * P u) p :=
    ((continuousAt_const.mul (hr.pow 2)).mul hPs).sub (continuousAt_const.mul hP)
  have hB : ContinuousAt (fun u => r u ^ 2 * a u * Pw u / 2) p :=
    (((hr.pow 2).mul ha).mul hPw).div_const _
  have hFourAngle : ContinuousAt (fun u => 4 * a u) p := continuousAt_const.mul ha
  have hDenR : ContinuousAt (fun u => 1 + r u) p := continuousAt_const.add hr
  have hCorrection := (hFourAngle.mul hB).div hDenR hDen
  exact (hl.mul ((hr.mul hA).sub hCorrection)).add
    ((continuousAt_const.mul hB).mul (hk.pow 3))

set_option maxHeartbeats 4000000 in
private theorem trial_deriv_cont {f g : Plane → ℂ} {p : Plane}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hDen : 1 + f p * g p ≠ 0) :
    ContinuousAt (fun u => radial (f u) (g u)) p ∧
    ContinuousAt (fun u => trialPoly (f u) (g u)) p ∧
    ContinuousAt (fun u => trialDeriv (f u) (g u)) p := by
  have hD : ContinuousAt (fun u => 1 + f u * g u) p := continuousAt_const.add (hf.mul hg)
  have hDs : 1 + g p * f p ≠ 0 := by rwa [mul_comm]
  have hr : ContinuousAt (fun u => radial (f u) (g u)) p :=
    (continuousAt_const.sub (hf.mul hg)).div hD hDen
  have hK : ContinuousAt (fun u => klein (f u) (g u)) p :=
    (continuousAt_const.mul hf).div hD hDen
  have hKs : ContinuousAt (fun u => klein (g u) (f u)) p :=
    (continuousAt_const.mul hg).div (continuousAt_const.add (hg.mul hf)) hDs
  have hA : ContinuousAt (fun u => angle (f u) (g u)) p :=
    ((hK.pow 4).add (hKs.pow 4)).div_const 2
  have hs : ContinuousAt (fun u => sideC (f u) (g u)) p :=
    continuousAt_const.mul (continuousAt_const.sub (hr.pow 2))
  have hw : ContinuousAt (fun u => angle (f u) (g u) ^ 2 / (4 : ℂ)) p :=
    (hA.pow 2).div_const 4
  let S := fun u : Plane => sideC (f u) (g u)
  let W := fun u : Plane => angle (f u) (g u) ^ 2 / 4
  obtain ⟨hPoly, hS, hW⟩ := polynomial_values_cont (S := S) (W := W) hs hw
  have hP : ContinuousAt (fun u => trialPoly (f u) (g u)) p := hPoly
  refine ⟨hr, hP, ?_⟩
  unfold trialDeriv
  exact derivative_expression_cont hr hK hKs hA hP hS hW (one_add_radial_ne_zero hDen)

private theorem columns_cont {f v vs : Plane → ℂ} {p : Plane}
    (hf : ContinuousAt f p) (hv : ContinuousAt v p) (hvs : ContinuousAt vs p) (hDisk : ‖f p‖ < 1) :
    ContinuousColumn (fun u => ⟨f u, conj (f u), v u, vs u⟩) p := by
  have hg : ContinuousAt (fun u => conj (f u)) p :=
    Complex.continuous_conj.continuousAt.comp hf
  obtain ⟨r, hrpos, _, hReal⟩ := radial_real hDisk
  have hRe : 0 < (radial (f p) (conj (f p))).re := by rwa [hReal, ofReal_re]
  have hD : 1 + f p * conj (f p) ≠ 0 := one_add_ne_zero (f p)
  have hDs : 1 + conj (f p) * f p ≠ 0 := by rwa [mul_comm]
  obtain ⟨hr, hP, hG⟩ := trial_deriv_cont hf hg hD
  obtain ⟨_, _, hGs⟩ := trial_deriv_cont hg hf hDs
  have hPower : ContinuousAt root (radial (f p) (conj (f p))) :=
    continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hRe))
  have hRoot : ContinuousAt (fun u => root (radial (f u) (conj (f u)))) p :=
    ContinuousAt.comp (g := root) (f := fun u : Plane => radial (f u) (conj (f u)))
      (x := p) hPower hr
  exact ⟨((continuousAt_const.mul (hr.pow 2)).mul hP).mul (hv.mul hG),
    ((continuousAt_const.mul (hr.pow 2)).mul hP).mul (hvs.mul hGs),
    hRoot.mul (hv.mul hG), hRoot.mul (hvs.mul hGs), (hr.mul hG).mul hGs⟩

private theorem translated_cont {f : Plane → ℂ} {p : Plane}
    (hf : ContinuousAt f p) (hDisk : ‖f p‖ < 1) {a b : ℂ} :
    ContinuousColumn (fun u => ⟨translate (f u), translate (conj (f u)),
      a * translatePhase (f u) (conj (f u)), b * translatePhase (conj (f u)) (f u)⟩) p := by
  have hg : ContinuousAt (fun u => conj (f u)) p :=
    Complex.continuous_conj.continuousAt.comp hf
  have hDisk' : ‖conj (f p)‖ < 1 := by rwa [norm_conj]
  have hDf := shiftV_ne_zero hDisk
  have hDg := shiftV_ne_zero hDisk'
  have hfD : ContinuousAt (fun u => (1 : ℂ) - shiftV * f u) p :=
    continuousAt_const.sub (continuousAt_const.mul hf)
  have hgD : ContinuousAt (fun u => (1 : ℂ) - shiftV * conj (f u)) p :=
    continuousAt_const.sub (continuousAt_const.mul hg)
  have hfT : ContinuousAt (fun u => translate (f u)) p :=
    (hf.sub continuousAt_const).div hfD hDf
  have hv : ContinuousAt (fun u => a * translatePhase (f u) (conj (f u))) p :=
    continuousAt_const.mul (hgD.div hfD hDf)
  have hvs : ContinuousAt (fun u => b * translatePhase (conj (f u)) (f u)) p :=
    continuousAt_const.mul (hfD.div hgD hDg)
  simpa only [KYNativeZMassComplex.translate_conj] using
    columns_cont hfT hv hvs (translate_in_disk hDisk)

set_option maxHeartbeats 1500000 in
private theorem rows_continuousWithinAt {J z w b bs f fs : Plane → ℂ} {p : Plane}
    (hJ : ContinuousWithinAt J unitSquare p) (hb : ContinuousWithinAt b unitSquare p) (hbs : ContinuousWithinAt bs unitSquare p)
    (hf : ContinuousWithinAt f unitSquare p) (hfs : ContinuousWithinAt fs unitSquare p)
    (hX : ContinuousColumn (fun u => columnX (z u) (w u)) p)
    (hY : ContinuousColumn (fun u => columnY (z u) (w u)) p)
    (hZ : ContinuousColumn (fun u => columnZ (z u) (w u)) p) :
    ContinuousWithinAt (fun u => sgC (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) unitSquare p ∧
    ContinuousWithinAt (fun u => ru2C (J u) (z u) (w u)) unitSquare p ∧
    ContinuousWithinAt (fun u => q1C (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) unitSquare p ∧
    ContinuousWithinAt (fun u => alphaC (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) unitSquare p := by
  obtain ⟨x, xs, a, aS, gX⟩ := hX
  obtain ⟨y, ys, d, dS, gY⟩ := hY
  obtain ⟨v, vs, e, eS, gZ⟩ := hZ
  let x := x.continuousWithinAt (s := unitSquare)
  let xs := xs.continuousWithinAt (s := unitSquare)
  let a := a.continuousWithinAt (s := unitSquare)
  let aS := aS.continuousWithinAt (s := unitSquare)
  let gX := gX.continuousWithinAt (s := unitSquare)
  let y := y.continuousWithinAt (s := unitSquare)
  let ys := ys.continuousWithinAt (s := unitSquare)
  let d := d.continuousWithinAt (s := unitSquare)
  let dS := dS.continuousWithinAt (s := unitSquare)
  let gY := gY.continuousWithinAt (s := unitSquare)
  let v := v.continuousWithinAt (s := unitSquare)
  let vs := vs.continuousWithinAt (s := unitSquare)
  let e := e.continuousWithinAt (s := unitSquare)
  let eS := eS.continuousWithinAt (s := unitSquare)
  let gZ := gZ.continuousWithinAt (s := unitSquare)
  have hE : ContinuousWithinAt (fun u => fieldSquare (b u) (bs u) (f u) (fs u)) unitSquare p :=
    ((continuousWithinAt_const.mul hf).mul hfs).mul ((continuousWithinAt_const.add (hb.mul hbs)).pow 2)
  have hFX : ContinuousWithinAt (fun u => fieldX (bs u) (fs u)) unitSquare p :=
    hfs.mul ((hbs.pow 2).sub continuousWithinAt_const)
  have hFXs : ContinuousWithinAt (fun u => fieldXs (b u) (f u)) unitSquare p :=
    hf.mul ((hb.pow 2).sub continuousWithinAt_const)
  have hFY : ContinuousWithinAt (fun u => fieldY (bs u) (fs u)) unitSquare p :=
    (continuousWithinAt_const.mul hfs).mul (continuousWithinAt_const.add (hbs.pow 2))
  have hFYs : ContinuousWithinAt (fun u => fieldYs (b u) (f u)) unitSquare p :=
    ((continuousWithinAt_const.mul hf).mul (continuousWithinAt_const.add (hb.pow 2))).neg
  have hFZ : ContinuousWithinAt (fun u => fieldZ (bs u) (fs u)) unitSquare p :=
    (continuousWithinAt_const.mul hfs).mul hbs
  have hFZs : ContinuousWithinAt (fun u => fieldZs (b u) (f u)) unitSquare p :=
    (continuousWithinAt_const.mul hf).mul hb
  refine ⟨(hJ.mul hE).mul ((gX.add gY).add gZ), ?_, ?_, ?_⟩
  · exact (hJ.mul ((((y.sub v).mul (ys.sub vs)).add ((v.sub x).mul (vs.sub xs))).add
      ((x.sub y).mul (xs.sub ys)))).div_const _
  · have h₁ := ((hFX.mul a).mul (y.sub v)).add ((hFXs.mul aS).mul (ys.sub vs))
    have h₂ := ((hFY.mul d).mul (v.sub x)).add ((hFYs.mul dS).mul (vs.sub xs))
    have h₃ := ((hFZ.mul e).mul (x.sub y)).add ((hFZs.mul eS).mul (xs.sub ys))
    exact (hJ.mul ((h₁.add h₂).add h₃)).div_const _
  · have h₁ := ((hFZ.mul a).mul d).sub ((hFZs.mul aS).mul dS)
    have h₂ := ((hFX.mul d).mul e).sub ((hFXs.mul dS).mul eS)
    have h₃ := ((hFY.mul e).mul a).sub ((hFYs.mul eS).mul aS)
    exact (hJ.mul ((h₁.add h₂).add h₃)).div_const _


structure RealRowsContinuous (c : ℝ) : Prop where
  sg : ContinuousOn (fun p : Plane => (sg c p.1 p.2).re) unitSquare
  ru2 : ContinuousOn (fun p : Plane => (ru2 c p.1 p.2).re) unitSquare
  q1 : ContinuousOn (fun p : Plane => (q1 c p.1 p.2).re) unitSquare
  alpha : ContinuousOn (fun p : Plane => (alpha c p.1 p.2).re) unitSquare

set_option maxHeartbeats 2000000 in
theorem real_rows_continuous {c : ℝ} (hc : 3 ≤ c) : RealRowsContinuous c := by
  let z := fun p : Plane => disk c p.1 p.2
  let w := fun p => conj (z p)
  let b := fun p : Plane => branch p.1 p.2
  let bs := fun p => conj (b p)
  let J := fun p : Plane => ((96 * KYNativeZArea.density c p.1 p.2 : ℝ) : ℂ)
  let f := fun p => (1 - z p * w p) ^ 2 * lowerEuler (b p ^ 4) ^ 4
  let fs := fun p => conj (f p)
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
  have hInput (p : Plane) (hp : p ∈ unitSquare) :
      diskC c (p.1 : ℂ) (p.2 : ℂ) = z p ∧
      diskC c (p.1 : ℂ) (-(p.2 : ℂ)) = w p ∧
      branchC (p.1 : ℂ) (p.2 : ℂ) = b p ∧ branchC (p.1 : ℂ) (-(p.2 : ℂ)) = bs p ∧
      densityC c (p.1 : ℂ) (p.2 : ℂ) = J p ∧
      fieldFactor c (p.1 : ℂ) (p.2 : ℂ) = f p ∧
      fieldFactor c (p.1 : ℂ) (-(p.2 : ℂ)) = fs p := by
    have hZ := disk_real hc₀ p.1 p.2
    have hW := disk_partner hc₀ hp.1 hp.2
    have hB := branch_real p.1 p.2
    have hF : fieldFactor c (p.1 : ℂ) (p.2 : ℂ) = f p := by
      simp only [fieldFactor, hZ, hW, hB, f, z, w, b]
    exact ⟨hZ, hW, hB, branch_partner p.1 p.2, density_real hc₀ hp.1 hp.2,
      hF, (fieldFactor_conj hc₀ hp.1 hp.2).trans (congrArg conj hF)⟩
  have hC (p : Plane) (hp : p ∈ unitSquare) :
      ContinuousWithinAt (fun u => sgC (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) unitSquare p ∧
      ContinuousWithinAt (fun u => ru2C (J u) (z u) (w u)) unitSquare p ∧
      ContinuousWithinAt (fun u => q1C (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) unitSquare p ∧
      ContinuousWithinAt (fun u => alphaC (J u) (z u) (w u) (b u) (bs u) (f u) (fs u)) unitSquare p := by
    have hz : ContinuousAt z p := KYNativeZDensityContinuity.disk_continuousAt hc hp
    have hw : ContinuousAt w p := Complex.continuous_conj.continuousAt.comp hz
    have hb : ContinuousAt b p := branch_continuous.continuousAt
    have hbs : ContinuousAt bs p := Complex.continuous_conj.continuousAt.comp hb
    have hJ : ContinuousWithinAt J unitSquare p :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.mul (KYNativeZDensityContinuity.density_continuousOn hc p hp))
    have hf : ContinuousAt f p :=
      ((continuousAt_const.sub (hz.mul hw)).pow 2).mul ((lower_continuous hp).pow 4)
    have hfs : ContinuousAt fs p := Complex.continuous_conj.continuousAt.comp hf
    have hDisk : ‖z p‖ < 1 :=
      (KYNativeZDiskUniform.disk_norm_le hc hp.1 hp.2).trans_lt (by norm_num)
    have hX : ContinuousColumn (fun u => columnX (z u) (w u)) p := by
      simpa only [columnX, one_mul] using translated_cont hz hDisk (a := 1) (b := 1)
    have hY : ContinuousColumn (fun u => columnY (z u) (w u)) p := by
      have hTurn : ContinuousAt (fun u => turn (z u)) p := continuousAt_const.mul hz
      have hT : ‖turn (z p)‖ < 1 := by rwa [turn_norm]
      simpa only [columnY, w, turn_partner] using
        translated_cont hTurn hT (a := turn 1) (b := turnPartner 1)
    have hZ : ContinuousColumn (fun u => columnZ (z u) (w u)) p :=
      columns_cont hz continuousAt_const continuousAt_const hDisk
    exact rows_continuousWithinAt hJ hb.continuousWithinAt hbs.continuousWithinAt
      hf.continuousWithinAt hfs.continuousWithinAt hX hY hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun p : Plane => (sgC (J p) (z p) (w p) (b p) (bs p) (f p) (fs p)).re) (fun p hp => Complex.continuous_re.continuousAt.comp_continuousWithinAt (hC p hp).1) ?_
    intro p hp
    obtain ⟨hZ, hW, hB, hBs, hJ, hF, hFs⟩ := hInput p hp
    simp only [sg, chartRow, hZ, hW, hB, hBs, hJ, hF, hFs]
  · refine ContinuousOn.congr (f := fun p : Plane => (ru2C (J p) (z p) (w p)).re) (fun p hp => Complex.continuous_re.continuousAt.comp_continuousWithinAt (hC p hp).2.1) ?_
    intro p hp
    obtain ⟨hZ, hW, _, _, hJ, _, _⟩ := hInput p hp
    simp only [ru2, hZ, hW, hJ]
  · refine ContinuousOn.congr (f := fun p : Plane => (q1C (J p) (z p) (w p) (b p) (bs p) (f p) (fs p)).re) (fun p hp => Complex.continuous_re.continuousAt.comp_continuousWithinAt (hC p hp).2.2.1) ?_
    intro p hp
    obtain ⟨hZ, hW, hB, hBs, hJ, hF, hFs⟩ := hInput p hp
    simp only [q1, chartRow, hZ, hW, hB, hBs, hJ, hF, hFs]
  · refine ContinuousOn.congr (f := fun p : Plane => (alphaC (J p) (z p) (w p) (b p) (bs p) (f p) (fs p)).re) (fun p hp => Complex.continuous_re.continuousAt.comp_continuousWithinAt (hC p hp).2.2.2) ?_
    intro p hp
    obtain ⟨hZ, hW, hB, hBs, hJ, hF, hFs⟩ := hInput p hp
    simp only [alpha, chartRow, hZ, hW, hB, hBs, hJ, hF, hFs]

end Bolza.KYBall.KYNativeZDerivativeRealContinuity
#print axioms Bolza.KYBall.KYNativeZDerivativeRealContinuity.real_rows_continuous

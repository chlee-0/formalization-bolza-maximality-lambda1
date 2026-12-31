/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZNineValueTrace
import Bolza.KYBall.KYNativeZN2Quadrature
import Bolza.KYBall.KYNativeZMassContinuity

/-! Joint continuity of the three remaining value rows on the real square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineValueContinuity

open Complex Set
open ThinPartFermi (Plane)
open Bolza.Ac0060KyNineIntegrands (n2 n2C n2C_real)
open KYNativeZNineValueAnalytic (f2C sfC u2C valueRows_real)
open KYNativeZChart (disk)
open private diskTrial translate turn from Bolza.KYBall.KYNativeZMassSum
open private trial_continuous klein_continuous translate_continuousAt from
  Bolza.KYBall.KYNativeZMassContinuity

local notation "unitSquare" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

set_option maxHeartbeats 1500000 in
theorem continuousOn_rows {c : ℝ} (hc : 3 ≤ c) :
    ContinuousOn (fun p : Plane => (f2C c p.1 p.2).re) unitSquare ∧
    ContinuousOn (fun p : Plane => (sfC (n2C c p.1 p.2) c p.1 p.2).re) unitSquare ∧
    ContinuousOn (fun p : Plane => (u2C c p.1 p.2).re) unitSquare := by
  let z := fun p : Plane => disk c p.1 p.2
  let a := fun p : Plane => diskTrial (translate (z p)) ^ 2
  let b := fun p : Plane => diskTrial (translate (turn (z p))) ^ 2
  let d := fun p : Plane => diskTrial (z p) ^ 2
  let s := fun p : Plane => a p + b p + d p
  let J := fun p : Plane => 96 * KYNativeZArea.density c p.1 p.2
  let N := fun p : Plane => n2 c p.1 p.2
  have hCols (p : Plane) (hp : p ∈ unitSquare) :
      ContinuousWithinAt a unitSquare p ∧ ContinuousWithinAt b unitSquare p ∧
        ContinuousWithinAt d unitSquare p := by
    have hz : ContinuousAt z p := KYNativeZDensityContinuity.disk_continuousAt hc hp
    have hNorm : ‖z p‖ < 1 := (KYNativeZDiskUniform.disk_norm_le hc hp.1 hp.2).trans_lt (by norm_num)
    have hTrial : Continuous diskTrial := trial_continuous.comp klein_continuous
    have hTurn : Continuous turn := by unfold turn; fun_prop
    have hNormTurn : ‖turn (z p)‖ < 1 :=
      (KYNativeZMassRealGeometry.turned_klein (z p)).1.trans_lt hNorm
    have hX : ContinuousAt (fun u => translate (z u)) p :=
      ContinuousAt.comp (g := translate) (f := z) (x := p) (translate_continuousAt hNorm) hz
    have hY : ContinuousAt (fun u => translate (turn (z u))) p :=
      ContinuousAt.comp (g := translate) (f := turn ∘ z) (x := p)
        (translate_continuousAt hNormTurn) (hTurn.continuousAt.comp hz)
    exact ⟨((hTrial.continuousAt.comp hX).pow 2).continuousWithinAt,
      ((hTrial.continuousAt.comp hY).pow 2).continuousWithinAt,
      ((hTrial.continuousAt.comp hz).pow 2).continuousWithinAt⟩
  have hJ : ContinuousOn J unitSquare :=
    continuousOn_const.mul (KYNativeZDensityContinuity.density_continuousOn hc)
  have hN : ContinuousOn N unitSquare := KYNativeZN2Quadrature.continuousOn_n2 hc
  have hA : ContinuousOn a unitSquare := fun p hp => (hCols p hp).1
  have hB : ContinuousOn b unitSquare := fun p hp => (hCols p hp).2.1
  have hD : ContinuousOn d unitSquare := fun p hp => (hCols p hp).2.2
  have hSum : ContinuousOn s unitSquare := (hA.add hB).add hD
  have hF2 : ContinuousOn (fun p => J p * s p ^ 2) unitSquare := hJ.mul (hSum.pow 2)
  have hSF : ContinuousOn (fun p => 3 * N p * s p) unitSquare :=
    (continuousOn_const.mul hN).mul hSum
  have hU2 : ContinuousOn (fun p => J p * ((b p - d p) ^ 2 + (d p - a p) ^ 2 +
      (a p - b p) ^ 2) / 3) unitSquare :=
    (hJ.mul ((((hB.sub hD).pow 2).add ((hD.sub hA).pow 2)).add ((hA.sub hB).pow 2))).div_const _
  refine ⟨hF2.congr ?_, hSF.congr ?_, hU2.congr ?_⟩
  · intro p hp
    simpa only [J, s, a, b, d, z, ofReal_re] using
      congrArg Complex.re (valueRows_real hc hp.1 hp.2 (N p)).1
  · intro p hp
    change (sfC (n2C c p.1 p.2) c p.1 p.2).re = 3 * N p * s p
    rw [n2C_real hc hp.1 hp.2]
    simpa only [J, N, s, a, b, d, z, ofReal_re] using
      congrArg Complex.re (valueRows_real hc hp.1 hp.2 (N p)).2.1
  · intro p hp
    simpa only [J, a, b, d, z, ofReal_re] using
      congrArg Complex.re (valueRows_real hc hp.1 hp.2 (N p)).2.2

end Bolza.KYBall.KYNativeZNineValueContinuity

#print axioms Bolza.KYBall.KYNativeZNineValueContinuity.continuousOn_rows

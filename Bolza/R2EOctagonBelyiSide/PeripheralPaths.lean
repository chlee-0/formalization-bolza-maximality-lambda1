/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.DeckMonodromy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Move the endpoints of an ordinary lift while increasing the peripheral radius to one half. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PeripheralPaths

open Set Topology
open Bolza.R2CCyclicCoverIdentification.Base (U puncturedPlane)
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization)
open Bolza.R2EOctagonBelyiSide.CommonBase
open Bolza.R2EOctagonBelyiSide.Deck (DeckGroup)
open Bolza.R2EOctagonBelyiSide.DeckMonodromy

def mark (midpoint : Bool) : ℂ := if midpoint then 1 else 0

def signedRadius (midpoint : Bool) (ρ : ℝ) : ℂ := if midpoint then -(ρ : ℂ) else (ρ : ℂ)

def circleArg (midpoint : Bool) (ρ : ℝ) (s : unitInterval) : ℂ :=
  signedRadius midpoint ρ * wave s

theorem circleArg_norm (midpoint : Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : unitInterval) :
    ‖circleArg midpoint ρ s‖ = ρ := by
  rw [circleArg, norm_mul, norm_wave, mul_one]
  cases midpoint
  · change ‖(ρ : ℂ)‖ = ρ
    exact Complex.norm_of_nonneg hρ
  · change ‖-(ρ : ℂ)‖ = ρ
    rw [norm_neg]
    exact Complex.norm_of_nonneg hρ

theorem circleArg_periodic (midpoint : Bool) (ρ : ℝ) :
    circleArg midpoint ρ 1 = circleArg midpoint ρ 0 := by
  simp only [circleArg, wave_one, wave_zero]

theorem circleArg_continuous (midpoint : Bool) (ρ : ℝ) : Continuous (circleArg midpoint ρ) :=
  continuous_const.mul wave_continuous

theorem circle_mem (midpoint : Bool) {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2) (s : unitInterval) :
    mark midpoint + circleArg midpoint ρ s ∈ puncturedPlane := by
  have hn := circleArg_norm midpoint hρ.le s
  have h0 : circleArg midpoint ρ s ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact hρ.ne' hn.symm
  have h1 : circleArg midpoint ρ s ≠ 1 := by
    intro he
    rw [he, norm_one] at hn
    rw [← hn] at hsmall
    norm_num at hsmall
  have hn1 : circleArg midpoint ρ s ≠ -1 := by
    intro he
    rw [he, norm_neg, norm_one] at hn
    rw [← hn] at hsmall
    norm_num at hsmall
  cases midpoint
  · change (0 : ℂ) + circleArg false ρ s ≠ 0 ∧ 0 + circleArg false ρ s ≠ 1
    simpa only [zero_add] using And.intro h0 h1
  · change (1 : ℂ) + circleArg true ρ s ≠ 0 ∧ 1 + circleArg true ρ s ≠ 1
    exact ⟨fun he => hn1 (by
      calc
        circleArg true ρ s = (1 + circleArg true ρ s) - 1 := (add_sub_cancel_left _ _).symm
        _ = -1 := by rw [he, zero_sub]),
      fun he => h0 (add_left_cancel (he.trans (add_zero (1 : ℂ)).symm))⟩

def circle (midpoint : Bool) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2) (s : unitInterval) : U :=
  ⟨mark midpoint + circleArg midpoint ρ s, circle_mem midpoint hρ hsmall s⟩

def radiusAt (ρ : ℝ) (t : unitInterval) : ℝ := ρ + (1 / 2 - ρ) * (t : ℝ)

theorem radiusAt_pos {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2) (t : unitInterval) :
    0 < radiusAt ρ t :=
  add_pos_of_pos_of_nonneg hρ (mul_nonneg (sub_nonneg.mpr hsmall) t.property.1)

theorem radiusAt_le {ρ : ℝ} (hsmall : ρ ≤ 1 / 2) (t : unitInterval) :
    radiusAt ρ t ≤ 1 / 2 := by
  calc
    radiusAt ρ t ≤ ρ + (1 / 2 - ρ) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr hsmall))
    _ = _ := by ring

def circleFamily (midpoint : Bool) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2) :
    C(unitInterval × unitInterval, U) where
  toFun ts := circle midpoint (radiusAt ρ ts.1) (radiusAt_pos hρ hsmall ts.1)
    (radiusAt_le hsmall ts.1) ts.2
  continuous_toFun := by
    have hr : Continuous (fun ts : unitInterval × unitInterval => (radiusAt ρ ts.1 : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp continuous_fst)))
    have hs : Continuous (fun ts : unitInterval × unitInterval => signedRadius midpoint (radiusAt ρ ts.1)) := by
      cases midpoint <;> first | exact hr | exact hr.neg
    exact (continuous_const.add (hs.mul (wave_continuous.comp continuous_snd))).subtype_mk _

theorem circleFamily_zero (midpoint : Bool) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2)
    (s : unitInterval) : circleFamily midpoint ρ hρ hsmall (0, s) = circle midpoint ρ hρ hsmall s := by
  apply Subtype.ext
  change mark midpoint + circleArg midpoint (radiusAt ρ 0) s = _
  have he : radiusAt ρ 0 = ρ := by
    change ρ + (1 / 2 - ρ) * 0 = ρ
    rw [mul_zero, add_zero]
  rw [he] <;> rfl

def peripheralPath (midpoint : Bool) : Path basePt basePt := if midpoint then loop1 else loop0

theorem circleFamily_one (midpoint : Bool) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2)
    (s : unitInterval) : circleFamily midpoint ρ hρ hsmall (1, s) = peripheralPath midpoint s := by
  apply Subtype.ext
  change mark midpoint + circleArg midpoint (radiusAt ρ 1) s = _
  have he : radiusAt ρ 1 = 1 / 2 := by
    change ρ + (1 / 2 - ρ) * 1 = 1 / 2
    ring
  rw [he]
  cases midpoint
  · change (0 : ℂ) + ((↑(1 / 2 : ℝ) : ℂ) * wave s) = (loop0 s : ℂ)
    rw [coe_loop0]
    push_cast <;> ring
  · change (1 : ℂ) + (-(↑(1 / 2 : ℝ) : ℂ) * wave s) = (loop1 s : ℂ)
    rw [coe_loop1]
    push_cast <;> ring

theorem circleFamily_closed (midpoint : Bool) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2)
    (t : unitInterval) : circleFamily midpoint ρ hρ hsmall (t, 1) =
      circleFamily midpoint ρ hρ hsmall (t, 0) := by
  apply Subtype.ext
  exact congrArg (mark midpoint + ·) (circleArg_periodic midpoint (radiusAt ρ t))

/-- Homotopy lifting preserves the endpoint deck transformation as the marked circle expands. -/
theorem peripheral_of_small_lift (N : Normalization) (midpoint : Bool) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : ρ ≤ 1 / 2) (g : DeckGroup) (L : C(unitInterval, RegularOctagon N))
    (hL : ∀ s, regularProjection N (L s) = circle midpoint ρ hρ hsmall s)
    (hdeck : L 1 = regularDeck N g (L 0)) :
    ∃ a : Fiber N, monodromy N (FundamentalGroup.fromPath (.mk (peripheralPath midpoint))) a =
      fiberDeck N g a := by
  let cov := regularProjection_covering N
  let H := circleFamily midpoint ρ hρ hsmall
  have h0 (s : unitInterval) : H (0, s) = regularProjection N (L s) :=
    (circleFamily_zero midpoint ρ hρ hsmall s).trans (hL s).symm
  let K := cov.liftHomotopy H L h0
  have hK (t s : unitInterval) : regularProjection N (K (t, s)) = H (t, s) :=
    congrFun (cov.liftHomotopy_lifts H L h0) (t, s)
  let endTrack (t : unitInterval) := K (t, 1)
  let deckStartTrack (t : unitInterval) := regularDeck N g (K (t, 0))
  have hproject : regularProjection N ∘ endTrack = regularProjection N ∘ deckStartTrack := by
    funext t
    change regularProjection N (K (t, 1)) = regularProjection N (regularDeck N g (K (t, 0)))
    rw [regularProjection_deck, hK t 1, hK t 0]
    exact circleFamily_closed midpoint ρ hρ hsmall t
  have hinitial : endTrack 0 = deckStartTrack 0 := by
    calc
      K (0, 1) = L 1 := cov.liftHomotopy_zero H L h0 1
      _ = regularDeck N g (L 0) := hdeck
      _ = regularDeck N g (K (0, 0)) :=
        congrArg (regularDeck N g) (cov.liftHomotopy_zero H L h0 0).symm
  have he : endTrack = deckStartTrack :=
    cov.eq_of_comp_eq (K.continuous.comp (continuous_id.prodMk continuous_const))
      ((regularDeck_continuous N g).comp (K.continuous.comp (continuous_id.prodMk continuous_const)))
      hproject 0 hinitial
  have hEnds (t : unitInterval) : K (t, 1) = regularDeck N g (K (t, 0)) := congrFun he t
  let Γ : C(unitInterval, RegularOctagon N) :=
    ⟨fun s => K (1, s), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let γ := peripheralPath midpoint
  have hp (s : unitInterval) : regularProjection N (Γ s) = γ s :=
    (hK 1 s).trans (circleFamily_one midpoint ρ hρ hsmall s)
  let a : Fiber N := ⟨Γ 0, (hp 0).trans γ.source⟩
  refine ⟨a, Subtype.ext ?_⟩
  change (cov.monodromy (.mk γ) a : RegularOctagon N) = regularDeck N g (Γ 0)
  exact (cov.monodromy_eq_apply_one (γ := γ) (e := a) (Γ := Γ) (funext hp) rfl).trans (hEnds 1)

end Bolza.R2EOctagonBelyiSide.PeripheralPaths

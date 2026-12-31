/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.PowerTurn
public import Bolza.R2EOctagonBelyiSide.CenterRotation
public import Bolza.R2EOctagonBelyiSide.MidpointGeometry
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NormNum

/-! The positive turns in the center and midpoint charts end at the specified deck translates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.MarkedTurns

open Topology
open scoped UpperHalfPlane
open Bolza.R2DCurvePeripheralMonodromy.Loops (wave)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CayleyRotation
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.Points (halfTurn_midpoint)
open Bolza.R2EOctagonBelyiSide.PowerTurn
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open ThinPartCayleySchwarz (toDisk fromDisk)
open ThinPartEmbeddedCollar (ambientProjection_continuous)

theorem cayley_midpoint_halfTurn (w : ℍ) :
    toDisk Points.midpoint ((h : ℍ ≃ᵢ ℍ) w) = (-1 : ℂ) * toDisk Points.midpoint w := by
  obtain ⟨ζ, _, hζ⟩ := exists_cayley_multiplier (h : ℍ ≃ᵢ ℍ)
    (DeckComplex.triangle_motion_analytic h) Points.midpoint halfTurn_midpoint
  have hpow := cayley_multiplier_pow (h : ℍ ≃ᵢ ℍ) Points.midpoint ζ hζ 2
  let a := fromDisk Points.midpoint (1 / 2)
  have ha : toDisk Points.midpoint a = (1 / 2 : ℂ) := by
    apply toDisk_fromDisk
    rw [norm_div, norm_one, Complex.norm_two]
    norm_num
  have he : toDisk Points.midpoint ((↑(h ^ (2 : ℕ)) : ℍ ≃ᵢ ℍ) a) =
      ζ ^ 2 * toDisk Points.midpoint a := hpow a
  rw [h_pow_two] at he
  change toDisk Points.midpoint a = ζ ^ 2 * toDisk Points.midpoint a at he
  rw [ha] at he
  have hsq : ζ ^ 2 = (1 : ℂ) := by
    apply mul_right_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    rw [one_mul, ← he]
  have hne : ζ ≠ 1 := by
    intro h1
    apply MidpointGeometry.halfTurn_center_ne
    apply toDisk_injective Points.midpoint
    change toDisk Points.midpoint ((h : ℍ ≃ᵢ ℍ) Points.center) = toDisk Points.midpoint Points.center
    rw [hζ, h1, one_mul]
  have hneg : ζ = -1 := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (one_pow 2).symm)).resolve_left hne
  rw [hζ, hneg]

private theorem pOct_power_turn {z : ℍ} (P : PowerChartAt z) (g : triangleGroup)
    (hg : ∀ w : ℍ, toDisk z ((g : ℍ ≃ᵢ ℍ) w) = rootTurn P.degree 1 * toDisk z w)
    (v : C(unitInterval, ℂ)) (hv : ∀ s, ‖v s‖ < P.radius) (hperiod : v 1 = v 0) :
    ∃ Γ : C(unitInterval, XOct), Γ 0 = pOct (fromDisk z (v 0)) ∧ Γ 1 = q g • Γ 0 ∧
      (∀ s, triangleMap (Γ s) ∈ P.chart.source) ∧
      ∀ s, P.chart (triangleMap (Γ s)) = (v s) ^ P.degree * wave s := by
  obtain ⟨L, h₀, h₁, hs, hp⟩ := exists_power_turn_lift P g hg v hv hperiod
  let Γ : C(unitInterval, XOct) :=
    ⟨pOct ∘ L, (ambientProjection_continuous octagonGroup).comp L.continuous⟩
  refine ⟨Γ, congrArg pOct h₀, ?_, ?_, ?_⟩
  · change pOct (L 1) = q g • pOct (L 0)
    rw [h₀, h₁, q_smul_pOct]
  · intro s
    change triangleMap (pOct (L s)) ∈ P.chart.source
    rw [triangleMap_pOct]
    exact hs s
  · intro s
    change P.chart (triangleMap (pOct (L s))) = _
    rw [triangleMap_pOct]
    exact hp s

theorem center_turn_lift (P : PowerChartAt Points.center) (hn : P.degree = 8)
    (v : C(unitInterval, ℂ)) (hv : ∀ s, ‖v s‖ < P.radius) (hperiod : v 1 = v 0) :
    ∃ Γ : C(unitInterval, XOct), Γ 0 = pOct (fromDisk Points.center (v 0)) ∧
      Γ 1 = q r • Γ 0 ∧ (∀ s, triangleMap (Γ s) ∈ P.chart.source) ∧
      ∀ s, P.chart (triangleMap (Γ s)) = (v s) ^ (8 : ℕ) * wave s := by
  have hg w : toDisk Points.center ((r : ℍ ≃ᵢ ℍ) w) = rootTurn P.degree 1 * toDisk Points.center w := by
    rw [hn, rootTurn_eight_one]
    exact CenterRotation.cayley_center_generator w
  simpa only [hn] using pOct_power_turn P r hg v hv hperiod

theorem midpoint_turn_lift (P : PowerChartAt Points.midpoint) (hn : P.degree = 2)
    (v : C(unitInterval, ℂ)) (hv : ∀ s, ‖v s‖ < P.radius) (hperiod : v 1 = v 0) :
    ∃ Γ : C(unitInterval, XOct), Γ 0 = pOct (fromDisk Points.midpoint (v 0)) ∧
      Γ 1 = q r ^ (4 : ℕ) • Γ 0 ∧ (∀ s, triangleMap (Γ s) ∈ P.chart.source) ∧
      ∀ s, P.chart (triangleMap (Γ s)) = (v s) ^ (2 : ℕ) * wave s := by
  have hg w : toDisk Points.midpoint ((h : ℍ ≃ᵢ ℍ) w) =
      rootTurn P.degree 1 * toDisk Points.midpoint w := by
    rw [hn, rootTurn_two_one]
    exact cayley_midpoint_halfTurn w
  simpa only [hn, q_halfTurn] using pOct_power_turn P h hg v hv hperiod

end Bolza.R2EOctagonBelyiSide.MarkedTurns

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedChart
public import Bolza.R2EOctagonBelyiSide.LocalRootFactor
public import Bolza.R2EOctagonBelyiSide.PeripheralPaths
public import Bolza.R2EOctagonBelyiSide.MarkedTurns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum

/-! Lift small positive circles in the literal marked sphere coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.NormalizedTurns

open Filter Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2DCurvePeripheralMonodromy.Loops (wave norm_wave)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.CommonBase
open Bolza.R2EOctagonBelyiSide.Deck (q_smul_pOct DeckGroup)
open Bolza.R2EOctagonBelyiSide.DeckMonodromy
open Bolza.R2EOctagonBelyiSide.LocalRootFactor
open Bolza.R2EOctagonBelyiSide.NormalizedChart
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.PeripheralPaths
open Bolza.R2EOctagonBelyiSide.PowerTurn
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open ThinPartCayleySchwarz (toDisk)
open ThinPartEmbeddedCollar (ambientProjection_continuous)

theorem regularProjection_eq_coe (N : Normalization) (x : RegularOctagon N)
    (y : Bolza.R2CCyclicCoverIdentification.Base.U)
    (h : betaOct N x.val = ((y : ℂ) : OnePoint ℂ)) : regularProjection N x = y := by
  apply regularBaseHomeomorph.injective
  change regularBaseHomeomorph (regularBaseHomeomorph.symm
    ((branchValuesᶜ).restrictPreimage (betaOct N) x)) = regularBaseHomeomorph y
  rw [regularBaseHomeomorph.apply_symm_apply]
  exact Subtype.ext h

/-- The periodic root factor absorbs the holomorphic change from the power chart
to the normalized finite coordinate. -/
theorem circle_root_factor (N : Normalization) (z : ℍ) (midpoint : Bool)
    (hm : N.map (pTriangle z) = (mark midpoint : OnePoint ℂ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∃ v : C(unitInterval, ℂ), v 1 = v 0 ∧
        ∀ s, ‖v s‖ < (powerChartAt z).radius ∧
          N.map.symm ((mark midpoint + circleArg midpoint ρ s : ℂ) : OnePoint ℂ) ∈
            (powerChartAt z).chart.source ∧
          inverseCoordinate N z (mark midpoint) (circleArg midpoint ρ s) =
            v s ^ (powerChartAt z).degree * wave s := by
  let P := powerChartAt z
  let m := mark midpoint
  let f := inverseCoordinate N z m
  have hf : AnalyticAt ℂ f 0 := inverseCoordinate_analytic N z m hm
  have hf0 : f 0 = 0 := inverseCoordinate_zero N z m hm
  obtain ⟨ε, hε, G, hGc, hG⟩ := exists_local_root_factor f hf hf0
    (inverseCoordinate_deriv_ne_zero N z m hm) P.degree_pos
  have hball : ∀ᶠ w : ℂ in 𝓝 0, f w ∈ ball 0 (P.radius ^ P.degree) := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [hf0]
    exact ball_mem_nhds _ (pow_pos P.radius_pos _)
  have hs : ∀ᶠ w : ℂ in 𝓝 0,
      N.map.symm ((m + w : ℂ) : OnePoint ℂ) ∈ P.chart.source :=
    inverseCoordinate_source N z m hm
  have hεevent : ∀ᶠ w : ℂ in 𝓝 0, w ∈ ball 0 ε := ball_mem_nhds _ hε
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (hεevent.and (hball.and hs) :
      {w : ℂ | w ∈ ball 0 ε ∧ f w ∈ ball 0 (P.radius ^ P.degree) ∧
        N.map.symm ((m + w : ℂ) : OnePoint ℂ) ∈ P.chart.source} ∈ 𝓝 0)
  let ρ : ℝ := min (δ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (by norm_num)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hd (s : unitInterval) : circleArg midpoint ρ s ∈ ball 0 δ := by
    rw [mem_ball_zero_iff, circleArg_norm midpoint hρ.le]
    exact hρδ
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (signedRadius midpoint ρ) P.degree_pos
  let v : C(unitInterval, ℂ) := ⟨fun s => c * G (circleArg midpoint ρ s),
    continuous_const.mul (hGc.comp_continuous (circleArg_continuous midpoint ρ)
      (fun s => (hδsub (hd s)).1))⟩
  have hpow (s : unitInterval) : f (circleArg midpoint ρ s) = v s ^ P.degree * wave s := by
    let w := circleArg midpoint ρ s
    calc
      f w = w * G w ^ P.degree := (hG w (hδsub (hd s)).1).2
      _ = (c * G w) ^ P.degree * wave s := by
        change (signedRadius midpoint ρ * wave s) * G w ^ P.degree = _
        rw [mul_pow, hc]
        ac_rfl
  refine ⟨ρ, hρ, min_le_right _ _, v, ?_, fun s => ⟨?_, (hδsub (hd s)).2.2, hpow s⟩⟩
  · change c * G (circleArg midpoint ρ 1) = c * G (circleArg midpoint ρ 0)
    rw [circleArg_periodic]
  · apply (pow_lt_pow_iff_left₀ (norm_nonneg _) P.radius_pos.le P.degree_pos.ne').mp
    have hlt : ‖f (circleArg midpoint ρ s)‖ < P.radius ^ P.degree :=
      mem_ball_zero_iff.mp (hδsub (hd s)).2.1
    rw [hpow s, norm_mul, norm_pow, norm_wave, mul_one] at hlt
    exact hlt

/-- A marked positive circle in the normalized base has a lift with the specified deck end. -/
theorem normalized_circle_lift (N : Normalization) (z : ℍ) (midpoint : Bool)
    (hm : N.map (pTriangle z) = (mark midpoint : OnePoint ℂ))
    (g : triangleGroup)
    (hg : ∀ w : ℍ, toDisk z ((g : ℍ ≃ᵢ ℍ) w) =
      rootTurn (powerChartAt z).degree 1 * toDisk z w) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 2) (L : C(unitInterval, RegularOctagon N)),
      (∀ s, regularProjection N (L s) = circle midpoint ρ hρ hsmall s) ∧
      L 1 = regularDeck N (q g) (L 0) := by
  obtain ⟨ρ, hρ, hsmall, v, hv, hdata⟩ := circle_root_factor N z midpoint hm
  let P := powerChartAt z
  obtain ⟨Γ, h₀, h₁, hs, hp⟩ := exists_power_turn_lift P g hg v (fun s => (hdata s).1) hv
  have hβ (s : unitInterval) :
      betaOct N (pOct (Γ s)) = ((circle midpoint ρ hρ hsmall s : ℂ) : OnePoint ℂ) := by
    let w := ((circle midpoint ρ hρ hsmall s : ℂ) : OnePoint ℂ)
    have hy : N.map.symm w ∈ P.chart.source := (hdata s).2.1
    have he : P.chart (pTriangle (Γ s)) = P.chart (N.map.symm w) :=
      (hp s).trans (hdata s).2.2.symm
    change N.map (triangleMap (pOct (Γ s))) = w
    rw [triangleMap_pOct, P.chart.injOn (hs s) hy he, N.map.apply_symm_apply]
  have hreg (s : unitInterval) : betaOct N (pOct (Γ s)) ∈ branchValuesᶜ := by
    rw [hβ]
    exact (coe_mem_regular_iff _).mpr (circle midpoint ρ hρ hsmall s).property
  let L : C(unitInterval, RegularOctagon N) := ⟨fun s => ⟨pOct (Γ s), hreg s⟩,
    ((ambientProjection_continuous octagonGroup).comp Γ.continuous).subtype_mk _⟩
  refine ⟨ρ, hρ, hsmall, L, fun s => regularProjection_eq_coe N (L s) _ (hβ s), Subtype.ext ?_⟩
  change pOct (Γ 1) = q g • pOct (Γ 0)
  rw [h₀, h₁, q_smul_pOct]

end Bolza.R2EOctagonBelyiSide.NormalizedTurns

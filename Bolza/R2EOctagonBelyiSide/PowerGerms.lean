/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.TriangleCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Holomorphic germs of the powered charts and their changes away from the chart center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PowerGerms

open Filter Metric Set Topology
open scoped UpperHalfPlane ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open Bolza.R2EOctagonBelyiSide.PowerDisk
open Bolza.R2EOctagonBelyiSide.LocalPower
open Bolza.R2EOctagonBelyiSide.DeckComplex (triangle_motion_analytic)
open Bolza.R2EOctagonBelyiSide.CayleyRotation (toDisk_fromDisk)
open ThinPartCayleySchwarz (toDisk toDisk_analytic fromDisk fromDisk_toDisk fromDisk_analyticAt)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

local notation "IC" => 𝓘(ℂ)

theorem chart_projection_analytic {z : ℍ} (P : PowerChartAt z) (w : ℍ)
    (hw : pTriangle w ∈ P.chart.source) :
    ContMDiffAt IC IC ω (P.chart ∘ pTriangle) w := by
  rw [P.source_eq] at hw
  obtain ⟨v, hv, he⟩ := hw
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff triangleGroup w v).mp he.symm
  let motion : ℍ → ℍ := (g : ℍ ≃ᵢ ℍ)
  have hsource : upstairsDisk z P.radius ∈ 𝓝 (motion w) := by
    change upstairsDisk z P.radius ∈ 𝓝 ((g : ℍ ≃ᵢ ℍ) w)
    rw [hg]
    exact (upstairsDisk_open z P.radius).mem_nhds hv
  have hmotion : ContMDiffAt IC IC ω motion w := triangle_motion_analytic g w
  have hbase := ((toDisk_analytic z) (motion w)).comp w hmotion
  have hp : ContDiffAt ℂ ω (fun a : ℂ => a ^ P.degree) (toDisk z (motion w)) :=
    contDiffAt_id.pow P.degree
  have hcomp : ContMDiffAt IC IC ω (fun x => powerCoordinate z P.degree (motion x)) w :=
    hp.contMDiffAt.comp w hbase
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hmotion.continuousAt.preimage_mem_nhds hsource] with x hx
  have heq : pTriangle x = pTriangle (motion x) :=
    (ambientProjection_eq_iff triangleGroup x (motion x)).mpr ⟨g, rfl⟩
  change P.chart (pTriangle x) = powerCoordinate z P.degree (motion x)
  rw [heq, P.chart_projection _ hx]

private theorem transition_power_germ {z u : ℍ} (P : PowerChartAt z) (Q : PowerChartAt u)
    (a : ℂ) (ha : a ∈ ball 0 P.radius) :
    ((Q.chart ∘ pTriangle) ∘ fromDisk z) =ᶠ[𝓝 a]
      (P.chart.symm.trans Q.chart) ∘ (fun t : ℂ => t ^ P.degree) := by
  filter_upwards [isOpen_ball.mem_nhds ha] with t ht
  have ht1 : ‖t‖ < 1 := (mem_ball_zero_iff.mp ht).trans P.radius_lt_one
  have htInv : toDisk z (fromDisk z t : ℂ) = t := toDisk_fromDisk z ht1
  have hw : fromDisk z t ∈ upstairsDisk z P.radius := by
    change toDisk z (fromDisk z t : ℂ) ∈ ball 0 P.radius
    rwa [htInv]
  have hm : pTriangle (fromDisk z t) ∈ P.chart.source := by
    rw [P.source_eq]
    exact ⟨fromDisk z t, hw, rfl⟩
  have hc : P.chart (pTriangle (fromDisk z t)) = t ^ P.degree := by
    rw [P.chart_projection _ hw, powerCoordinate, htInv]
  change Q.chart (pTriangle (fromDisk z t)) = (P.chart.symm.trans Q.chart) (t ^ P.degree)
  rw [OpenPartialHomeomorph.trans_apply, ← hc, P.chart.left_inv hm]

theorem transition_analyticAt_nonzero {z u : ℍ} (P : PowerChartAt z) (Q : PowerChartAt u)
    {b : ℂ} (hb : b ∈ (P.chart.symm.trans Q.chart).source) (hb0 : b ≠ 0) :
    AnalyticAt ℂ (P.chart.symm.trans Q.chart : ℂ → ℂ) b := by
  rw [OpenPartialHomeomorph.trans_source] at hb
  have hP : P.chart.symm b ∈ P.chart.source := P.chart.map_target hb.1
  rw [P.source_eq] at hP
  obtain ⟨v, hv, hvs⟩ := hP
  have hvQ : pTriangle v ∈ Q.chart.source := by
    rw [hvs]
    exact hb.2
  let a := toDisk z (v : ℂ)
  have ha : a ∈ ball 0 P.radius := hv
  have hav : fromDisk z a = v := fromDisk_toDisk z v
  have hbpow : a ^ P.degree = b := by
    change powerCoordinate z P.degree v = b
    rw [← P.chart_projection v hv, hvs, P.chart.right_inv hb.1]
  have ha0 : a ≠ 0 := by
    intro hz
    exact hb0 (by rw [← hbpow, hz, zero_pow P.degree_pos.ne'])
  have hn : (P.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.degree_pos.ne'
  have hf : AnalyticAt ℂ (fun t : ℂ => t ^ P.degree) a := analyticAt_id.pow P.degree
  have hd : deriv (fun t : ℂ => t ^ P.degree) a ≠ 0 := by
    rw [deriv_pow_field]
    exact mul_ne_zero hn (pow_ne_zero _ ha0)
  have hQ : ContMDiffAt IC IC ω (Q.chart ∘ pTriangle) (fromDisk z a) := by
    rw [hav]
    exact chart_projection_analytic Q v hvQ
  have ha1 : ‖a‖ < 1 := (mem_ball_zero_iff.mp ha).trans P.radius_lt_one
  have hG : AnalyticAt ℂ ((Q.chart ∘ pTriangle) ∘ fromDisk z) a :=
    (hQ.comp a (fromDisk_analyticAt z a ha1)).contDiffAt.analyticAt
  rw [← hbpow]
  exact (analyticAt_comp_iff_of_deriv_ne_zero hf hd).mp
    (hG.congr (transition_power_germ P Q a ha))

end Bolza.R2EOctagonBelyiSide.PowerGerms

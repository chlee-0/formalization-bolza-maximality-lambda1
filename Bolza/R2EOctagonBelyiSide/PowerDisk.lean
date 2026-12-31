/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.LocalPower
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum

/-! The filled power map on a genuine open Cayley disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PowerDisk

open Metric Set Topology
open scoped UpperHalfPlane ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.CayleyRotation
open Bolza.R2EOctagonBelyiSide.LocalPower
open ThinPartCayleySchwarz (fromDisk fromDisk_analyticAt fromDisk_toDisk fromDisk_zero toDisk
  toDisk_analytic)

/-- The actual part of the upper half-plane lying over a centered Euclidean disk. -/
def upstairsDisk (z : ℍ) (δ : ℝ) : Set ℍ := (fun w : ℍ => toDisk z w) ⁻¹' ball 0 δ

theorem upstairsDisk_open (z : ℍ) (δ : ℝ) : IsOpen (upstairsDisk z δ) :=
  isOpen_ball.preimage (toDisk_analytic z).continuous

theorem exists_upstairsDisk_subset_ball (z : ℍ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ upstairsDisk z δ ⊆ ball z ρ := by
  have hc : ContinuousAt (fromDisk z) (0 : ℂ) :=
    (fromDisk_analyticAt z 0 (by simp)).continuousAt
  have hU : (fromDisk z) ⁻¹' ball z ρ ∈ nhds (0 : ℂ) := by
    apply hc.preimage_mem_nhds
    rw [fromDisk_zero]
    exact Metric.ball_mem_nhds _ hρ
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  refine ⟨δ, hδ, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro w hw
  have hmem : toDisk z w ∈ ball 0 ε :=
    Metric.ball_subset_ball (min_le_left _ _) hw
  have hh := hsub hmem
  change fromDisk z (toDisk z w) ∈ ball z ρ at hh
  simpa only [fromDisk_toDisk] using hh

private theorem cayley_isOpenMap (z : ℍ) : IsOpenMap (fun w : ℍ => toDisk z w) := by
  intro U hU
  exact (diskChart z).isOpen_image_of_subset_source hU (Set.subset_univ _)

private theorem complex_power_isOpenMap (n : ℕ) (hn : 0 < n) :
    IsOpenMap (fun v : ℂ => v ^ n) := by
  have ha : AnalyticOnNhd ℂ (fun v : ℂ => v ^ n) univ := fun _ _ => analyticAt_id.pow n
  rcases ha.is_constant_or_isOpenMap with ⟨v, hv⟩ | hopen
  · have he : (0 : ℂ) ^ n = (1 : ℂ) ^ n := (hv 0).trans (hv 1).symm
    rw [zero_pow hn.ne', one_pow] at he
    exact (zero_ne_one he).elim
  · exact hopen

theorem powerCoordinate_mapsTo (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ) :
    MapsTo (powerCoordinate z n) (upstairsDisk z δ) (ball 0 (δ ^ n)) := by
  intro w hw
  apply mem_ball_zero_iff.mpr
  rw [powerCoordinate, norm_pow]
  exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hw) (norm_nonneg _) hn.ne'

/-- The power coordinate as a continuous map between the actual open disks. -/
def powerDiskMap (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ) :
    C(upstairsDisk z δ, ball (0 : ℂ) (δ ^ n)) :=
  ⟨(powerCoordinate_mapsTo z n hn δ).restrict
      (powerCoordinate z n) (upstairsDisk z δ) (ball 0 (δ ^ n)),
    Continuous.restrict (powerCoordinate_mapsTo z n hn δ) ((toDisk_analytic z).continuous.pow n)⟩

theorem powerDiskMap_open (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ) :
    IsOpenMap (powerDiskMap z n hn δ) :=
  ((complex_power_isOpenMap n hn).comp (cayley_isOpenMap z)).mapsToRestrict
    (upstairsDisk_open z δ) (powerCoordinate_mapsTo z n hn δ)

theorem powerDiskMap_surjective (z : ℍ) (n : ℕ) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) : Function.Surjective (powerDiskMap z n hn δ) := by
  intro v
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (v : ℂ) hn
  have hna : ‖a‖ < δ := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg a) hδ.le hn.ne').mp
    rw [← norm_pow, ha]
    exact mem_ball_zero_iff.mp v.property
  have he : toDisk z (fromDisk z a : ℂ) = a := toDisk_fromDisk z (hna.trans hδ1)
  have hmem : fromDisk z a ∈ upstairsDisk z δ := by
    change toDisk z (fromDisk z a : ℂ) ∈ ball 0 δ
    rw [he]
    exact mem_ball_zero_iff.mpr hna
  refine ⟨⟨fromDisk z a, hmem⟩, Subtype.ext ?_⟩
  change powerCoordinate z n (fromDisk z a) = (v : ℂ)
  rw [powerCoordinate, he, ha]

end Bolza.R2EOctagonBelyiSide.PowerDisk

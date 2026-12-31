/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesNestedBandSpans
import Bolza.HyperellipticQuotientEdgeCapRoundModelHulls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPlanarThickening

open Set Metric Topology TauCeti
open G4TorusSidesAnnulusBank G4TorusSidesJordanBanks
open G4TorusSidesNestedJordanChart G4TorusSidesNestedBandSpans
open HyperellipticQuotientEdgeCapRoundModelHulls (inside_round_rim)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem small_initial_strip {Y : Type*} [TopologicalSpace Y]
    (F : unitInterval × UnitAddCircle → Y) (hF : Continuous F) {U : Set Y} (hU : IsOpen U)
    (h₀ : range (fun θ : UnitAddCircle => F (0, θ)) ⊆ U) :
    ∃ r : unitInterval, 0 < r ∧ r < 1 ∧
      F '' (Iic r ×ˢ (univ : Set UnitAddCircle)) ⊆ U := by
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hbase : ({0} : Set unitInterval) ×ˢ (univ : Set UnitAddCircle) ⊆ F ⁻¹' U := by
    rintro ⟨s, θ⟩ ⟨hs, _⟩
    have hs₀ : s = 0 := hs
    subst s
    exact h₀ (mem_range_self θ)
  obtain ⟨V, W, hV, _, hV₀, hW, hrect⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hF) hbase
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 (hV₀ (mem_singleton _))
  let d : ℝ := min (1 / 2) (ε / 2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd₁ : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let r : unitInterval := ⟨d, hd.le, hd₁.le⟩
  refine ⟨r, hd, hd₁, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply hrect
  refine ⟨hball ?_, hW (mem_univ _)⟩
  change dist u.1.val (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg u.1.property.1]
  have hrle : u.1.val ≤ d := hu.1
  exact hrle.trans_lt ((min_le_right _ _).trans_lt (by linarith))

/-- Every filled planar Jordan disk has a larger Jordan disk in any
given open neighborhood. Use a short initial band of a nested annulus. -/
theorem exists_thickened_jordan_disk {J U : Set ℂ} (hJ : IsJordanCurve J)
    (hU : IsOpen U) (hJU : filledHull J ⊆ U) :
    ∃ I : Set ℂ, IsJordanCurve I ∧ filledHull J ⊆ interior (filledHull I) ∧ filledHull I ⊆ U := by
  obtain ⟨hJc, _, ⟨D⟩⟩ := filledHull_marked_banks hJ
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr norm_one
  let w := D.chart.symm ⟨1, sphere_subset_closedBall h1⟩
  have hwJ : w.val ∈ J := (D.boundary w).mp (by
    change (D.chart (D.chart.symm _)).val ∈ sphere (0 : ℂ) 1
    rw [D.chart.apply_symm_apply]
    exact h1)
  obtain ⟨R, hR, hbig⟩ := hJc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℂ)
  let r := R + 1
  have hr : 0 < r := by dsimp [r]; linarith
  let O := sphere (0 : ℂ) r
  have hO : IsJordanCurve O := by
    rw [← Subtype.range_val (s := O)]
    exact (TauCeti.sphereCircleHomeomorph (0 : ℂ) hr).isJordanCurve_range
      continuous_subtypeVal Subtype.val_injective
  have hOn : O.Nonempty := ⟨(r : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])⟩
  have hn : filledHull J ⊆ inside O := by
    rw [inside_round_rim hr hO]
    exact fun _ hz => mem_ball.mpr ((mem_closedBall.mp (hbig hz)).trans_lt (by dsimp [r]; linarith))
  obtain ⟨E, h₀, h₁⟩ := exists_marked_nested_band hJ hO hn ⟨w.val, hwJ⟩ hOn
  obtain ⟨t, ht₀, ht₁, htU⟩ := small_initial_strip (Subtype.val ∘ E)
    (continuous_subtypeVal.comp E.continuous) hU (h₀.subset.trans (subset_filledHull.trans hJU))
  obtain ⟨hsub, hI, hEq⟩ := initial_band_is_jordan_disk hJ hO hn E h₀ h₁ t ht₀ ht₁
  refine ⟨level E t, hI, ?_, hEq.symm.subset.trans (union_subset hJU htU)⟩
  rwa [← hEq]

end Bolza.G4TorusSidesPlanarThickening

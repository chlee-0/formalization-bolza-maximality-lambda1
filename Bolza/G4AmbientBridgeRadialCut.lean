/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularCut
import Bolza.HyperellipticQuotientEdgeCapRoundModelHulls
import TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeRadialCut

open Set Metric TauCeti
open Bolza.PeakTriple.AnnularCut
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (Seam)
open Bolza.HyperellipticQuotientEdgeCapRoundModelHulls (filledHull_round_rim)

private theorem norm_ray (u : ℂ) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖s • u‖ = s := by rw [norm_smul_of_nonneg hs, hu, mul_one]

private theorem first_exit {J : Set ℂ} (hJ : IsJordanCurve J)
    (hD : closedBall (0 : ℂ) 1 ⊆ inside J) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ r : ℝ, 1 < r ∧ r • u ∈ J ∧ ∀ s ∈ Ioo 1 r, s • u ∈ inside J := by
  let f (s : ℝ) := s • u
  have hf : Continuous f := continuous_id.smul continuous_const
  obtain ⟨R, hR, hball⟩ := (inside_bounded hJ).subset_closedBall_lt (1 : ℝ) (0 : ℂ)
  let T := Icc (1 : ℝ) (R + 1) ∩ f ⁻¹' (inside J)ᶜ
  have hTc : IsCompact T := isCompact_Icc.inter_right ((inside_open hJ).isClosed_compl.preimage hf)
  have hlast : R + 1 ∈ T := by
    refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
    intro h
    have h' := mem_closedBall_zero_iff.mp (hball h)
    rw [show ‖f (R + 1)‖ = R + 1 from norm_ray u hu (by linarith)] at h'
    linarith
  obtain ⟨r, hr, hmin⟩ := hTc.exists_isMinOn ⟨R + 1, hlast⟩ continuous_id.continuousOn
  have hr₁ : 1 < r := by
    apply lt_of_le_of_ne hr.1.1
    intro he
    have h₁ : f 1 ∈ inside J := hD (mem_closedBall_zero_iff.mpr (norm_ray u hu zero_le_one).le)
    exact hr.2 (he ▸ h₁)
  have hstay (s : ℝ) (hs : s ∈ Ioo 1 r) : f s ∈ inside J := by
    by_contra h
    have hm : s ∈ T := ⟨⟨hs.1.le, hs.2.le.trans hr.1.2⟩, h⟩
    exact hs.2.not_ge (hmin hm)
  have hc : r ∈ closure (Ioo (1 : ℝ) r) := by
    rw [closure_Ioo hr₁.ne]
    exact ⟨hr₁.le, le_rfl⟩
  have himage : f '' Ioo (1 : ℝ) r ⊆ inside J := by
    rintro _ ⟨s, hs, rfl⟩
    exact hstay s hs
  have hclosed : f r ∈ closure (inside J) :=
    closure_mono himage (image_closure_subset_closure_image hf (mem_image_of_mem f hc))
  have hfront : f r ∈ frontier (inside J) := ⟨hclosed, fun h => hr.2 (interior_subset h)⟩
  rw [show frontier (inside J) = J from hJ.frontier_filledHull_sdiff] at hfront
  exact ⟨r, hr₁, hfront, hstay⟩

private theorem radial_seam {J : Set ℂ} {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 1 < r)
    (hstay : ∀ s ∈ Ioo 1 r, s • u ∈ inside J) :
    ∃ S : Seam (inside J \ closedBall (0 : ℂ) 1) u (r • u),
      range S.path ⊆ (fun s : ℝ => s • u) '' Icc 1 r := by
  let P := (Path.segment (1 : ℝ) r).map (continuous_id.smul continuous_const :
    Continuous (fun s : ℝ => s • u))
  let A : Path u (r • u) := P.cast (one_smul ℝ u).symm rfl
  have hA (t : unitInterval) : A t = (Path.segment (1 : ℝ) r t) • u := rfl
  have hm (t : unitInterval) : Path.segment (1 : ℝ) r t ∈ Icc 1 r := by
    have h : Path.segment (1 : ℝ) r t ∈ range (Path.segment (1 : ℝ) r) := mem_range_self t
    rwa [Path.range_segment, segment_eq_Icc hr.le] at h
  refine ⟨⟨A, ?_, ?_⟩, ?_⟩
  · intro t s he
    apply Path.segment_injective_of_ne hr.ne
    have h := congrArg (fun w : ℂ => ‖w‖) he
    rw [hA, hA, norm_ray u hu (zero_le_one.trans (hm t).1),
      norm_ray u hu (zero_le_one.trans (hm s).1)] at h
    exact h
  · rintro _ ⟨⟨t, rfl⟩, ht⟩
    let s := Path.segment (1 : ℝ) r t
    have hs₁ : 1 < s := lt_of_le_of_ne (hm t).1 (fun h => ht (Or.inl (by rw [hA]; change s • u = u; rw [← h, one_smul])))
    have hsr : s < r := lt_of_le_of_ne (hm t).2 (fun h => ht (Or.inr (by rw [hA]; change s • u = r • u; rw [h])))
    refine ⟨hstay s ⟨hs₁, hsr⟩, fun h => ?_⟩
    have hn := mem_closedBall_zero_iff.mp h
    rw [hA, norm_ray u hu (zero_le_one.trans hs₁.le)] at hn
    exact hs₁.not_ge hn
  · rintro _ ⟨t, rfl⟩
    exact ⟨Path.segment (1 : ℝ) r t, hm t, (hA t).symm⟩

/-- The two opposite real rays supply disjoint spanning seams with the
original Jordan rims. The first contacts give the seam endpoints. -/
theorem exists_round_cut {J : Set ℂ} (hJ : IsJordanCurve J)
    (hD : closedBall (0 : ℂ) 1 ⊆ inside J) :
    ∃ P : Cut, P.outer = J ∧ P.inner = sphere (0 : ℂ) 1 := by
  let S : Set ℂ := sphere (0 : ℂ) 1
  have hS : IsJordanCurve S := by
    rw [← show range ((↑) : _root_.Circle → ℂ) = S from Subtype.range_val]
    exact (Homeomorph.refl _root_.Circle).isJordanCurve_range
      (continuous_subtypeVal : Continuous ((↑) : _root_.Circle → ℂ)) Subtype.val_injective
  have hball : filledHull S = closedBall (0 : ℂ) 1 := filledHull_round_rim zero_lt_one hS
  have hp : ‖(1 : ℂ)‖ = 1 := norm_one
  have hq : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  obtain ⟨a, ha, haJ, hA⟩ := first_exit hJ hD 1 hp
  obtain ⟨b, hb, hbJ, hB⟩ := first_exit hJ hD (-1) hq
  obtain ⟨A, hAr⟩ := radial_seam hp ha hA
  obtain ⟨B, hBr⟩ := radial_seam hq hb hB
  have hreal (s : ℝ) (u : ℂ) : (s • u).re = s * u.re := by rw [Complex.smul_re, smul_eq_mul]
  have hends : a • (1 : ℂ) ≠ b • (-1 : ℂ) := by
    intro he
    have h := congrArg Complex.re he
    rw [hreal, hreal, Complex.one_re, Complex.neg_re, Complex.one_re] at h
    linarith
  obtain ⟨O⟩ := exists_rim_arcs hJ haJ hbJ hends
  have hsign : (1 : ℂ) ≠ -1 := by
    intro he
    have h := congrArg Complex.re he
    rw [Complex.one_re, Complex.neg_re, Complex.one_re] at h
    linarith
  obtain ⟨I⟩ := exists_rim_arcs hS (mem_sphere_zero_iff_norm.mpr hp)
    (mem_sphere_zero_iff_norm.mpr hq) hsign
  have hdis : Disjoint (range A.path) (range B.path) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨s, hs, he⟩ := hAr hz
    obtain ⟨t, ht, hf⟩ := hBr hw
    have h := congrArg Complex.re (he.trans hf.symm)
    rw [hreal, hreal, Complex.one_re, Complex.neg_re, Complex.one_re] at h
    linarith [hs.1, ht.1]
  have hAs : range A.path.symm = range A.path := Path.symm_range A.path
  let F : Seam (inside J \ filledHull S) (a • (1 : ℂ)) 1 :=
    ⟨A.path.symm, A.injective.comp unitInterval.symm_involutive.injective, fun z hz => by
      rw [hball]
      apply A.proper
      rw [hAs, pair_comm] at hz
      exact hz⟩
  let G : Seam (inside J \ filledHull S) (-1 : ℂ) (b • (-1 : ℂ)) :=
    ⟨B.path, B.injective, by rw [hball]; exact B.proper⟩
  exact ⟨⟨J, S, _, _, _, _, O, I, by rw [hball]; exact hD, F, G, by
    change Disjoint (range A.path.symm) (range B.path)
    rwa [hAs]⟩, rfl, rfl⟩

end Bolza.G4AmbientBridgeRadialCut

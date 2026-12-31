/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoublePlanarCollar
public import Bolza.PaperSkeleton.MetricPants.EndComparison
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarEnds

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open EndComparison

/-- Inward radial distance from the indicated boundary circle of the
reference planar pants. -/
def gap (i : Fin 3) (p : Plane) : ℝ :=
  if i = 0 then 3 - ‖p‖ else ‖p - ThetaFamily.DoublePlanarCollar.center i‖ - 1 / 2

private theorem gap_continuous (i : Fin 3) : Continuous (gap i) := by
  unfold gap
  by_cases h : i = 0
  · simp only [if_pos h]
    fun_prop
  · simp only [if_neg h]
    fun_prop

theorem interior_iff (p : Plane) : p ∈ interior pantsRegion ↔ ∀ i, 0 < gap i p := by
  have he : pantsRegion =
      closedBall (0 : Plane) 3 ∩
        ((ball ((-1, 0) : Plane) (1 / 2))ᶜ ∩ (ball ((1, 0) : Plane) (1 / 2))ᶜ) := by
    ext q
    simp only [pantsRegion, mem_setOf_eq, mem_inter_iff, mem_closedBall, mem_compl_iff,
      mem_ball, dist_eq_norm, sub_zero, not_lt]
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  rw [he, interior_inter, interior_inter, interior_compl, interior_compl,
    interior_closedBall _ (by norm_num : (3 : ℝ) ≠ 0),
    closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp only [mem_inter_iff, mem_compl_iff, mem_closedBall, mem_ball, dist_eq_norm, sub_zero, not_le]
  constructor
  · intro hp i
    fin_cases i <;> norm_num [gap, ThetaFamily.DoublePlanarCollar.center] <;> linarith [hp.1, hp.2.1, hp.2.2]
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    norm_num [gap, ThetaFamily.DoublePlanarCollar.center] at h₀ h₁ h₂
    exact ⟨by linarith, by linarith, by linarith⟩

private def band (i : Fin 3) (t : ℝ) : Set Plane := {p | 0 < gap i p ∧ gap i p < t}

private theorem norm_le_add (p c : Plane) : ‖p‖ ≤ ‖p - c‖ + ‖c‖ := by
  simpa only [sub_add_cancel] using norm_add_le (p - c) c

private theorem two_center_le (p c d : Plane) : ‖d - c‖ ≤ ‖p - c‖ + ‖p - d‖ := by
  simpa only [sub_sub_sub_cancel_left] using norm_sub_le (p - c) (p - d)

private theorem other_gap {i j : Fin 3} (hne : i ≠ j) {p : Plane} {t : ℝ}
    (ht : t ≤ 1 / 16) (hp : p ∈ band i t) : 1 / 16 < gap j p := by
  have hs₁ := norm_le_add p (1, 0)
  have hs₂ := norm_le_add p (-1, 0)
  have hs₃ := two_center_le p (-1, 0) (1, 0)
  have hn₁ : ‖((1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
  have hn₂ : ‖((-1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def, Real.norm_eq_abs]
  have hn₃ : ‖((1, 0) : Plane) - (-1, 0)‖ = 2 := by
    norm_num [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
  rw [hn₁] at hs₁
  rw [hn₂] at hs₂
  rw [hn₃] at hs₃
  have hp' : 0 < gap i p ∧ gap i p < t := hp
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | norm_num [gap, ThetaFamily.DoublePlanarCollar.center] at hp' ⊢
      linarith [hp'.1, hp'.2]

private theorem band_subset (i : Fin 3) {t : ℝ} (ht : t ≤ 1 / 16) :
    band i t ⊆ interior pantsRegion := by
  intro p hp
  apply (interior_iff p).mpr
  intro j
  by_cases h : i = j
  · exact h ▸ hp.1
  · exact (by norm_num : (0 : ℝ) < 1 / 16).trans (other_gap h ht hp)

private theorem radial_band_connected (c : Plane) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected {p : Plane | ‖p - c‖ ∈ Ioo a b} := by
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  have hs := isConnected_sphere hdim (0 : Plane) (show (0 : ℝ) ≤ 1 by norm_num)
  let f : Plane × ℝ → Plane := fun p => c + p.2 • p.1
  have hf : Continuous f := continuous_const.add (continuous_snd.smul continuous_fst)
  have he : f '' (sphere (0 : Plane) 1 ×ˢ Ioo a b) = {p | ‖p - c‖ ∈ Ioo a b} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using hu
      change ‖c + r • u - c‖ ∈ Ioo a b
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ha.trans hr.1).le, hu', mul_one]
    · intro p hp
      let r := ‖p - c‖
      have hr : r ∈ Ioo a b := hp
      have hr₀ := ha.trans hr.1
      refine ⟨(r⁻¹ • (p - c), r), ⟨?_, hr⟩, ?_⟩
      · rw [mem_sphere_iff_norm, sub_zero, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), inv_mul_cancel₀ hr₀.ne']
      · change c + r • (r⁻¹ • (p - c)) = p
        rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, add_sub_cancel]
  rw [← he]
  exact (hs.prod (isConnected_Ioo hab)).image f hf.continuousOn

private theorem band_connected (i : Fin 3) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 16) :
    IsConnected (band i t) := by
  fin_cases i
  · convert radial_band_connected (0 : Plane) (show 0 < 3 - t by linarith)
      (show 3 - t < 3 by linarith) using 1
    ext p
    change (0 < gap 0 p ∧ gap 0 p < t) ↔ ‖p - 0‖ ∈ Ioo (3 - t) 3
    simp only [gap, if_pos (rfl : (0 : Fin 3) = 0), if_true, sub_zero, mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · convert radial_band_connected (ThetaFamily.DoublePlanarCollar.center 1) (by norm_num : 0 < (1 / 2 : ℝ))
      (show (1 / 2 : ℝ) < 1 / 2 + t by linarith) using 1
    ext p
    change (0 < gap 1 p ∧ gap 1 p < t) ↔ ‖p - ThetaFamily.DoublePlanarCollar.center 1‖ ∈ Ioo (1 / 2) (1 / 2 + t)
    simp only [gap, if_neg (by decide +kernel : (1 : Fin 3) ≠ 0),
      if_neg (by decide +kernel : (2 : Fin 3) ≠ 0), mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · convert radial_band_connected (ThetaFamily.DoublePlanarCollar.center 2) (by norm_num : 0 < (1 / 2 : ℝ))
      (show (1 / 2 : ℝ) < 1 / 2 + t by linarith) using 1
    ext p
    change (0 < gap 2 p ∧ gap 2 p < t) ↔ ‖p - ThetaFamily.DoublePlanarCollar.center 2‖ ∈ Ioo (1 / 2) (1 / 2 + t)
    simp only [gap, if_neg (by decide +kernel : (1 : Fin 3) ≠ 0),
      if_neg (by decide +kernel : (2 : Fin 3) ≠ 0), mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- The collar tails in the planar pant, indexed by its three boundary
circles, with the outer circle at index zero. -/
def planarTail (r : Width) (i : Fin 3) : Set (interior pantsRegion) :=
  {p | gap i p.val < min r.val (1 / 16)}

private theorem planar_core (r : Width) : IsCompact (⋃ i, planarTail r i)ᶜ := by
  let t := min r.val (1 / 16)
  let K := closedBall (0 : Plane) 3 ∩ ⋂ i : Fin 3, {p | t ≤ gap i p}
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) 3).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (gap_continuous i))
  have hsub : K ⊆ interior pantsRegion := by
    intro p hp
    apply (interior_iff p).mpr
    exact fun i => (lt_min r.property (by norm_num : (0 : ℝ) < 1 / 16)).trans_le
      ((mem_iInter.mp hp.2) i)
  have he : (⋃ i, planarTail r i)ᶜ = Subtype.val ⁻¹' K := by
    ext p
    simp only [mem_compl_iff, mem_iUnion, not_exists, planarTail, mem_setOf_eq, not_lt,
      mem_preimage, mem_inter_iff, mem_iInter, K, t]
    have hp := (interior_iff p.val).mp p.property 0
    exact ⟨fun h => ⟨mem_closedBall_zero_iff.mpr (by simp [gap] at hp; linarith), h⟩, And.right⟩
  rw [he]
  exact IsInducing.subtypeVal.isCompact_preimage' hK (by simpa only [Subtype.range_coe] using hsub)

private theorem planar_escape (K : Set (interior pantsRegion)) (hK : IsCompact K) :
    ∃ r, Disjoint (⋃ i, planarTail r i) K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨1, zero_lt_one⟩, disjoint_empty _⟩
  have hmin (i : Fin 3) : ∃ a > 0, ∀ p ∈ K, a ≤ gap i p.val := by
    obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn hne
      ((gap_continuous i).comp continuous_subtypeVal).continuousOn
    exact ⟨gap i p.val, (interior_iff p.val).mp p.property i, fun q hq => hm hq⟩
  choose a ha hb using hmin
  let r := Finset.univ.inf' Finset.univ_nonempty a
  have hr : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => ha i
  refine ⟨⟨r, hr⟩, Set.disjoint_left.mpr ?_⟩
  intro p hp hpk
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact (not_lt_of_ge ((Finset.inf'_le _ (Finset.mem_univ i)).trans (hb i p hpk)))
    (hi.trans_le (min_le_left _ _))

def planarEnds : EndBasis (interior pantsRegion) (Fin 3) where
  tail := planarTail
  monotone_tail i r s hrs := by
    intro p hp
    change gap i p.val < min r.val (1 / 16) at hp
    change gap i p.val < min s.val (1 / 16)
    exact hp.trans_le (min_le_min_right _ (show r.val ≤ s.val from hrs))
  connected r i := by
    let t := min r.val (1 / 16)
    have hpos : 0 < t := lt_min r.property (by norm_num)
    have hle : t ≤ 1 / 16 := min_le_right _ _
    have h := band_connected i hpos hle
    have hp := h.preimage_of_isOpenMap Subtype.val_injective
      isOpen_interior.isOpenMap_subtypeVal (by
        rw [Subtype.range_coe]
        exact band_subset i hle)
    convert hp using 1
    ext p
    exact ⟨fun hp => ⟨(interior_iff p.val).mp p.property i, hp⟩, fun hp => hp.2⟩
  open_tail r i := by
    exact isOpen_lt ((gap_continuous i).comp continuous_subtypeVal) continuous_const
  disjoint r i j hij := Set.disjoint_left.mpr (by
    intro p hi hj
    have hh := other_gap hij (min_le_right r.val (1 / 16))
      (show p.val ∈ band i _ from ⟨(interior_iff p.val).mp p.property i, hi⟩)
    exact (not_lt_of_ge (min_le_right r.val (1 / 16))) (hh.trans hj))
  compact_core := by exact planar_core
  escapes := by exact planar_escape

end Bolza.PaperSkeleton.MetricPants.PlanarEnds

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.CuffReverseArclength

open Metric Topology

/-- An antitone lift which preserves short arclength differences has
constant sum with the real arclength coordinate. -/
theorem affine_of_antitone_local_arclength (F : ℝ → ℝ) (hanti : Antitone F)
    (hlocal : ∀ a : ℝ, ∃ r > 0, ∀ b ∈ ball a r, |F b - F a| = |b - a|)
    (s : ℝ) : F s = F 0 - s := by
  have hc : IsLocallyConstant (fun a : ℝ => F a + a) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro a
    obtain ⟨r, hr, h⟩ := hlocal a
    refine ⟨ball a r, isOpen_ball, mem_ball_self hr, fun b hb => ?_⟩
    have he := h b hb
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (hanti hab)), abs_of_nonneg (sub_nonneg.mpr hab)] at he
      linarith only [he]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hanti hba)), abs_of_nonpos (sub_nonpos.mpr hba)] at he
      linarith only [he]
  have he := congrFun (hc.eq_const 0) s
  change F s + s = F 0 + 0 at he
  linarith only [he]

private theorem short_coe_dist {L : ℝ} (hL : 0 < L) {a b : ℝ}
    (hab : |a - b| ≤ L / 2) : dist (a : AddCircle L) (b : AddCircle L) = |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (p := L) (ne_of_gt hL)).mpr
    (by simpa only [abs_of_pos hL] using hab)

/-- Circle distances agree with real arclength on sufficiently short
displacements of a continuous lift, on both the source and target. -/
theorem affine_of_antitone_isometric_lift {L : ℝ} (hL : 0 < L)
    {f : AddCircle L → AddCircle L} (hf : Isometry f)
    (F : C(ℝ, ℝ)) (hF : ∀ s : ℝ, (F s : AddCircle L) = f (s : AddCircle L))
    (hanti : Antitone F) (s : ℝ) : F s = F 0 - s := by
  refine affine_of_antitone_local_arclength F hanti (fun a => ?_) s
  have hhalf : 0 < L / 2 := half_pos hL
  have hcont : ContinuousAt (fun x : ℝ => F x) a := F.continuous.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (L / 2) hhalf
  refine ⟨min (L / 2) δ, lt_min hhalf hδ, fun b hb => ?_⟩
  obtain ⟨hbL, hbδ⟩ := lt_min_iff.mp (mem_ball.mp hb)
  have hb' : |b - a| ≤ L / 2 := by simpa only [Real.dist_eq] using hbL.le
  have hFb : |F b - F a| ≤ L / 2 := by simpa only [Real.dist_eq] using (hclose hbδ).le
  calc
    |F b - F a| = dist (F b : AddCircle L) (F a : AddCircle L) := (short_coe_dist hL hFb).symm
    _ = dist (b : AddCircle L) (a : AddCircle L) := by rw [hF b, hF a, hf.dist_eq]
    _ = |b - a| := short_coe_dist hL hb'

end Bolza.ThetaFamily.Symmetry.CuffReverseArclength

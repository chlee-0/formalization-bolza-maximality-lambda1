/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalStripHull

open Set Metric Topology

private def support (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private theorem support_continuous (z : ℂ) : Continuous (support z) :=
  (continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)

private theorem support_lt_on_sphere {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : w ≠ z) :
    support z w < support z z := by
  have hz' : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
  have hw' : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw]; norm_num
  have h := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h hz' hw'
  unfold support
  nlinarith only [h, hz', hw']

private theorem support_sublevel_convex (z : ℂ) (c : ℝ) : Convex ℝ {w | support z w ≤ c} := by
  intro x hx y hy a b ha hb hab
  have hx' : support z x ≤ c := hx
  have hy' : support z y ≤ c := hy
  change support z (a • x + b • y) ≤ c
  have he : support z (a • x + b • y) = a * support z x + b * support z y := by
    simp only [support, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  calc
    support z (a • x + b • y) = a * support z x + b * support z y := he
    _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private theorem hull_le_support_max {A : Set ℂ} (hA : IsCompact A) (hne : A.Nonempty) (z : ℂ) :
    ∃ w ∈ A, closedConvexHull ℝ A ⊆ {v | support z v ≤ support z w} := by
  obtain ⟨w, hw, hmax⟩ := hA.exists_isMaxOn hne (support_continuous z).continuousOn
  have hsub : A ⊆ {v | support z v ≤ support z w} := fun v hv => (isMaxOn_iff.mp hmax) v hv
  exact ⟨w, hw, closedConvexHull_min hsub (support_sublevel_convex z (support z w))
    (isClosed_le (support_continuous z) continuous_const)⟩

/-- The closed convex hull of a compact set of circular windows has
exactly those windows as its circular trace. -/
theorem closed_hull_rim_trace {A : Set ℂ} (hA : IsCompact A) (hS : A ⊆ sphere (0 : ℂ) 1) :
    closedConvexHull ℝ A ∩ sphere (0 : ℂ) 1 = A := by
  apply Subset.antisymm
  · rintro z ⟨hz, hzS⟩
    by_contra hn
    have hne : A.Nonempty := by
      by_contra h
      have hA0 : A = ∅ := not_nonempty_iff_eq_empty.mp h
      have hh : closedConvexHull ℝ A ⊆ (∅ : Set ℂ) :=
        closedConvexHull_min (by simp [hA0]) convex_empty isClosed_empty
      exact hh hz
    obtain ⟨w, hw, hmax⟩ := hull_le_support_max hA hne z
    have hlt := support_lt_on_sphere (mem_sphere_zero_iff_norm.mp hzS)
      (mem_sphere_zero_iff_norm.mp (hS hw)) (fun he => hn (by rw [← he]; exact hw))
    exact hlt.not_ge (hmax hz)
  · exact fun z hz => ⟨subset_closedConvexHull hz, hS hz⟩

theorem closed_hull_in_disk {A : Set ℂ} (hS : A ⊆ sphere (0 : ℂ) 1) :
    closedConvexHull ℝ A ⊆ closedBall (0 : ℂ) 1 :=
  closedConvexHull_min (hS.trans sphere_subset_closedBall) (convex_closedBall _ _) isClosed_closedBall

theorem compact_closed_hull_of_rim {A : Set ℂ} (hS : A ⊆ sphere (0 : ℂ) 1) :
    IsCompact (closedConvexHull ℝ A) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closedConvexHull (closed_hull_in_disk hS)

end Bolza.CutMeshPlanarNormalStripHull

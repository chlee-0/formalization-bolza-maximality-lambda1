/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSecantDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandSlices

open Set Metric Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalSecantDisk

private def transverse (p q : ℂ) (t : ℝ) : ℂ :=
  p + (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (q - p)

private theorem transverse_continuous (p q : ℂ) : Continuous (transverse p q) :=
  continuous_const.add ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)

private theorem transverse_coordinate {p q : ℂ} (hpq : p ≠ q) (t : ℝ) :
    chordSide p q (transverse p q t) = t := by
  have he : (transverse p q t - p) / (q - p) = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    apply (div_eq_iff (sub_ne_zero.mpr hpq.symm)).mpr
    unfold transverse
    ring
  rw [chordSide, he] <;> simp [Complex.add_im, Complex.mul_im]

private theorem transverse_zero_mem_ball {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    transverse p q 0 ∈ ball (0 : ℂ) 1 := by
  have he : transverse p q 0 = p + ((1 / 2 : ℝ) : ℂ) * (q - p) := by simp [transverse]
  have hp' : Complex.normSq p = 1 := by rw [← Complex.sq_norm, hp]; norm_num
  have hq' : Complex.normSq q = 1 := by rw [← Complex.sq_norm, hq]; norm_num
  have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr hpq.symm)
  have hm : Complex.normSq (transverse p q 0) < 1 := by
    rw [he, normSq_secant, hp', hq']
    nlinarith only [hpos]
  apply mem_ball_zero_iff.mpr
  by_contra! hn
  rw [← Complex.sq_norm] at hm
  nlinarith only [hm, hn, sq_nonneg (‖transverse p q 0‖ - 1)]

/-- All transverse levels in a sufficiently narrow closed band meet the
open disk, including both extreme levels of the band. -/
theorem exists_width_open_slices {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∃ z ∈ ball (0 : ℂ) 1, chordSide p q z = t := by
  have hopen : IsOpen (transverse p q ⁻¹' ball (0 : ℂ) 1) :=
    isOpen_ball.preimage (transverse_continuous p q)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (transverse_zero_mem_ball hp hq hpq)
  refine ⟨ε / 2, half_pos hε, fun t ht => ⟨transverse p q t, hball ?_, transverse_coordinate hpq t⟩⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact ht.trans_lt (half_lt_self hε)

end Bolza.CutMeshPlanarNormalBandSlices

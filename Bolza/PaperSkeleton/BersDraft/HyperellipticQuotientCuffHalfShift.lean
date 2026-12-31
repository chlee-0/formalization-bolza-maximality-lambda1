/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffHalfShift

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientCuffAxis HyperellipticQuotientCuffMotion
open Bolza.ThinBalancedCut.CuffGeometry
open Set

variable {X : GenusTwo}

private theorem real_isometry_translate_or_reflect (R : ℝ → ℝ) (hR : Isometry R) :
    (∀ t : ℝ, R t = R 0 + t) ∨ (∀ t : ℝ, R t = R 0 - t) := by
  have hone : |R 1 - R 0| = 1 := by
    simpa only [Real.dist_eq, sub_zero, abs_one] using hR.dist_eq 1 0
  have hsq (s t : ℝ) : (R s - R t) ^ 2 = (s - t) ^ 2 := by
    have hd := congrArg (fun x : ℝ => x ^ 2) (hR.dist_eq s t)
    simpa only [Real.dist_eq, sq_abs] using hd
  rcases le_total (R 0) (R 1) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hone
    left
    intro t
    have h := hsq t 1
    rw [show R 1 = R 0 + 1 by linarith only [hone]] at h
    nlinarith only [h, hsq t 0]
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hone
    right
    intro t
    have h := hsq t 1
    rw [show R 1 = R 0 - 1 by linarith only [hone]] at h
    nlinarith only [h, hsq t 0]

/-- On a fixed-free invariant cuff the involution acts by half a period. -/
theorem invariant_cuff_half_shift (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (hi : h.ι '' range c.path = range c.path)
    (hf : Disjoint (fixedPoints h) (range c.path)) (t : ℝ) :
    h.ι (c.periodicExtension t) = c.periodicExtension (t + 1 / 2) := by
  obtain ⟨R, hR, hR₀, hRc⟩ := exists_isometric_cuff_parameter h c hi
  have hno (s : ℝ) : h.ι (c.periodicExtension s) ≠ c.periodicExtension s := by
    intro he
    apply Set.disjoint_left.mp hf he
    rw [← range_periodic_cuff c]
    exact mem_range_self s
  rcases real_isometry_translate_or_reflect R hR with htrans | href
  · have hdouble : c.periodicExtension 0 = c.periodicExtension (R 0 + R 0) := by
      rw [← h.ι_invol (c.periodicExtension 0), hRc 0, hRc, htrans (R 0)]
    obtain ⟨k, hk⟩ := (cuff_eq_iff_integer c 0 (R 0 + R 0)).1 hdouble
    have hR₀' : 0 ≤ R 0 ∧ R 0 < 1 := hR₀
    have hl : (0 : ℝ) ≤ (k : ℝ) := by linarith only [hk, hR₀'.1]
    have hu : (k : ℝ) < 2 := by linarith only [hk, hR₀'.2]
    have hl' : (0 : ℤ) ≤ k := by exact_mod_cast hl
    have hu' : k < (2 : ℤ) := by exact_mod_cast hu
    have hk' : k = 0 ∨ k = 1 := by omega
    have ho : R 0 = 1 / 2 := by
      rcases hk' with rfl | rfl
      · norm_num at hk
        have hz : R 0 = 0 := by linarith only [hk]
        exact (hno 0 ((hRc 0).trans (congrArg c.periodicExtension hz))).elim
      · norm_num at hk
        linarith only [hk]
    rw [hRc t, htrans t, ho, add_comm]
  · have hfix : R (R 0 / 2) = R 0 / 2 := by
      rw [href (R 0 / 2)]
      ring
    exact (hno _ ((hRc _).trans (congrArg c.periodicExtension hfix))).elim

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffHalfShift

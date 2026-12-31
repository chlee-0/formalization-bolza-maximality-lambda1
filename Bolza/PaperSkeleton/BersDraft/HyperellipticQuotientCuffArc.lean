/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffProjection
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffArc

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientMetric HyperellipticQuotientOpen HyperellipticQuotientRegular
open HyperellipticQuotientCuffProjection
open Set
open scoped ENNReal

variable {X : GenusTwo}

/-- The parametrized projection of one half of a closed geodesic. -/
def cuffArc (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ) :
    Path (projectedCuff h c o 0) (projectedCuff h c o (1 / 2)) where
  toFun := fun t => projectedCuff h c o ((t : ℝ) / 2)
  continuous_toFun := (projected_cuff_continuous h c o).comp (continuous_subtypeVal.div_const 2)
  source' := by
    change projectedCuff h c o ((0 : ℝ) / 2) = _
    rw [zero_div]
  target' := rfl

private theorem half_param_mem (t : unitInterval) : (t : ℝ) / 2 ∈ Icc 0 (1 / 2) :=
  ⟨by linarith only [t.property.1], by linarith only [t.property.2]⟩

theorem cuffArc_injective (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) : Function.Injective (cuffArc h c o) := by
  intro s t he
  have he' := projected_cuff_half_injOn h c o ho (half_param_mem s) (half_param_mem t) he
  exact Subtype.ext (by linarith only [he'])

theorem cuffArc_range (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    range (cuffArc h c o) = project h '' range c.path := by
  rw [← projected_cuff_half_image h c o ho]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, half_param_mem t, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    let t : unitInterval := ⟨2 * s, by linarith only [hs.1], by linarith only [hs.2]⟩
    refine ⟨t, ?_⟩
    change projectedCuff h c o (2 * s / 2) = projectedCuff h c o s
    rw [show 2 * s / 2 = s by ring]

/-- The projected half-cuff meets the branch values only at its two ends. -/
theorem cuffArc_branch_iff (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) (t : unitInterval) :
    cuffArc h c o t ∈ project h '' fixedPoints h ↔ t = 0 ∨ t = 1 := by
  let s := (t : ℝ) / 2
  let x := c.periodicExtension (o + s)
  change project h x ∈ project h '' fixedPoints h ↔ _
  have he : project h x ∈ project h '' fixedPoints h ↔ x ∈ fixedPoints h := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (project_eq h y x).1 hyx with hxy | hxy
      · rwa [hxy]
      · change h.ι y = y at hy
        rwa [hxy, hy]
    · exact fun hx => mem_image_of_mem (project h) hx
  have hfixed : x ∈ fixedPoints h ↔ s = 0 ∨ s = 1 / 2 :=
    cuff_half_fixed_iff h c o ho (half_param_mem t)
  rw [he, hfixed]
  constructor
  · rintro (h₀ | h₁)
    · change (t : ℝ) / 2 = 0 at h₀
      exact Or.inl (Subtype.ext (by change (t : ℝ) = 0; linarith only [h₀]))
    · change (t : ℝ) / 2 = 1 / 2 at h₁
      exact Or.inr (Subtype.ext (by change (t : ℝ) = 1; linarith only [h₁]))
  · rintro (rfl | rfl)
    · left
      change (0 : ℝ) / 2 = 0
      norm_num
    · exact Or.inr rfl

/-- At a regular parameter the projection preserves the local distance
and arclength speed of the cuff. -/
theorem projected_cuff_local_distance (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (o t : ℝ) (ht : c.periodicExtension (o + t) ∉ fixedPoints h) :
    ∃ δ > 0, ∀ s u : ℝ, |s - t| < δ → |u - t| < δ →
      dist (projectedCuff h c o s) (projectedCuff h c o u) = c.length * |s - u| := by
  letI := intrinsicFiniteMetric X.val
  let x := c.periodicExtension (o + t)
  let r := dist x (h.ι x) / 4
  have hne : x ≠ h.ι x := fun he => ht he.symm
  have hr : 0 < r := div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨ε, hε, hlocal⟩ := c.locallyGeodesic (o + t)
  let δ := min ε (r / c.length)
  refine ⟨δ, lt_min hε (div_pos hr c.positive), fun s u hs hu => ?_⟩
  have hdist (v w : ℝ) (hv : |v - t| < δ) (hw : |w - t| < δ) :
      dist (c.periodicExtension (o + v)) (c.periodicExtension (o + w)) =
        c.length * |v - w| := by
    have hd := hlocal (o + v) (o + w)
      (by rw [show o + v - (o + t) = v - t by ring]; exact hv.trans_le (min_le_left _ _))
      (by rw [show o + w - (o + t) = w - t by ring]; exact hw.trans_le (min_le_left _ _))
    have hd' : intrinsicEDist X.val (c.periodicExtension (o + v)) (c.periodicExtension (o + w)) =
        ENNReal.ofReal (c.length * |v - w|) := by
      simpa only [show o + v - (o + w) = v - w by ring] using hd
    change (intrinsicEDist X.val _ _).toReal = _
    exact (congrArg ENNReal.toReal hd').trans
      (ENNReal.toReal_ofReal (mul_nonneg c.positive.le (abs_nonneg _)))
  have hb (v : ℝ) (hv : |v - t| < δ) : c.periodicExtension (o + v) ∈ nativeBall X.val x r := by
    change dist (c.periodicExtension (o + v)) (c.periodicExtension (o + t)) < r
    rw [hdist v t hv (by simpa only [sub_self, abs_zero] using
      (lt_min hε (div_pos hr c.positive) : 0 < δ))]
    rw [mul_comm]
    exact (lt_div_iff₀ c.positive).mp (hv.trans_le (min_le_right _ _))
  have hsep : 4 * r = dist x (h.ι x) := by
    dsimp only [r]
    ring
  exact (dist_project_of_mem_small_ball h x r hsep.le
    _ (hb s hs) _ (hb u hu)).trans (hdist s u hs hu)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffArc

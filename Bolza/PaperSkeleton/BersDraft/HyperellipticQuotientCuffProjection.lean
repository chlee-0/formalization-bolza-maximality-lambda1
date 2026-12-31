/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffProjection

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientMetric HyperellipticQuotientOpen HyperellipticQuotientCuffAxis
open Bolza.ThinBalancedCut.CuffGeometry
open Set
open scoped ENNReal

variable {X : GenusTwo}

/-- The arclength parametrization of the projected cuff with origin `o`. -/
def projectedCuff (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ) (t : ℝ) : Space h :=
  project h (c.periodicExtension (o + t))

private theorem shifted_cuff_eq (c : SimpleGeodesic X.val) (o s t : ℝ) :
    c.periodicExtension (o + s) = c.periodicExtension (o + t) ↔
      ∃ k : ℤ, t = s + (k : ℝ) := by
  rw [cuff_eq_iff_integer]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith only [hk]⟩

private theorem int_eq_zero_of_between {k : ℤ}
    (hl : (-1 : ℝ) < (k : ℝ)) (hu : (k : ℝ) < 1) : k = 0 := by
  have hl' : (-1 : ℤ) < k := by exact_mod_cast hl
  have hu' : k < (1 : ℤ) := by exact_mod_cast hu
  omega

private theorem int_eq_neg_one_or_zero {k : ℤ}
    (hl : (-1 : ℝ) ≤ (k : ℝ)) (hu : (k : ℝ) ≤ 0) : k = -1 ∨ k = 0 := by
  have hl' : (-1 : ℤ) ≤ k := by exact_mod_cast hl
  have hu' : k ≤ (0 : ℤ) := by exact_mod_cast hu
  omega

/-- Only the two ends of a half-period can be fixed by the reflection. -/
theorem cuff_half_fixed_iff (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) {t : ℝ} (ht : t ∈ Icc 0 (1 / 2)) :
    c.periodicExtension (o + t) ∈ fixedPoints h ↔ t = 0 ∨ t = 1 / 2 := by
  change h.ι (c.periodicExtension (o + t)) = c.periodicExtension (o + t) ↔ _
  rw [reflect_cuff h c o ho]
  constructor
  · intro he
    obtain ⟨k, hk⟩ := (shifted_cuff_eq c o t (-t)).1 he.symm
    have hk' := int_eq_neg_one_or_zero (k := k) (by linarith only [ht.2, hk]) (by linarith only [ht.1, hk])
    rcases hk' with rfl | rfl
    · right
      norm_num at hk
      linarith only [hk]
    · left
      norm_num at hk
      linarith only [hk]
  · intro ht
    apply Eq.symm
    apply (shifted_cuff_eq c o t (-t)).2
    rcases ht with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

/-- Restricting to half a period gives an injective quotient parametrization. -/
theorem projected_cuff_half_injOn (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    InjOn (projectedCuff h c o) (Icc 0 (1 / 2)) := by
  intro s hs t ht he
  change project h (c.periodicExtension (o + s)) =
    project h (c.periodicExtension (o + t)) at he
  rcases (project_eq h _ _).1 he with he | he
  · obtain ⟨k, hk⟩ := (shifted_cuff_eq c o s t).1 he.symm
    have hzero := int_eq_zero_of_between (k := k)
      (by linarith only [hs.2, ht.1, hk]) (by linarith only [hs.1, ht.2, hk])
    subst k
    simpa only [Int.cast_zero, add_zero] using hk.symm
  · rw [reflect_cuff h c o ho] at he
    obtain ⟨k, hk⟩ := (shifted_cuff_eq c o t (-s)).1 he
    have hends := int_eq_neg_one_or_zero (k := k) (by linarith only [hs.2, ht.2, hk])
      (by linarith only [hs.1, ht.1, hk])
    rcases hends with rfl | rfl
    · norm_num at hk
      linarith only [hs.2, ht.2, hk]
    · norm_num at hk
      linarith only [hs.1, ht.1, hk]

/-- The half-period covers the whole projected trace. -/
theorem projected_cuff_half_image (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    projectedCuff h c o '' Icc 0 (1 / 2) = project h '' range c.path := by
  have hp : Function.Periodic (fun t : ℝ => c.periodicExtension (o + t)) 1 := by
    intro t
    simpa only [add_assoc] using c.periodic (o + t)
  rw [← range_periodic_cuff c]
  apply Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩
    exact ⟨_, ⟨o + t, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨s, hs, he⟩ := hp.exists_mem_Ico₀ (zero_lt_one : (0 : ℝ) < 1) (t - o)
    change c.periodicExtension (o + (t - o)) = c.periodicExtension (o + s) at he
    rw [show o + (t - o) = t by ring] at he
    by_cases hhalf : s ≤ 1 / 2
    · exact ⟨s, ⟨hs.1, hhalf⟩, congrArg (project h) he.symm⟩
    · have hgt := lt_of_not_ge hhalf
      refine ⟨1 - s, ⟨by linarith only [hs.2], by linarith only [hgt]⟩, ?_⟩
      have hper := hp (-s)
      change c.periodicExtension (o + (-s + 1)) = c.periodicExtension (o + -s) at hper
      change project h (c.periodicExtension (o + (1 - s))) = project h (c.periodicExtension t)
      rw [show 1 - s = -s + 1 by ring, hper, ← reflect_cuff h c o ho, project_ι, he.symm]

/-- The quotient parametrization is continuous, using the actual cuff lift. -/
theorem projected_cuff_continuous (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ) :
    Continuous (projectedCuff h c o) := by
  obtain ⟨G, hG, hproj⟩ := exists_centered_cuff_axis c o
  have he : projectedCuff h c o = fun t : ℝ => project h (X.val.projection (G (c.length * t))) :=
    funext fun t => congrArg (project h) (hproj t).symm
  rw [he]
  exact (project_continuous h).comp ((ClosedGeodesicsLoops.projection_continuous X.val).comp
    (hG.continuous.comp (continuous_const.mul continuous_id)))

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffProjection

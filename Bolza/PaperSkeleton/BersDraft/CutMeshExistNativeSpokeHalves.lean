/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSplit
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSpokeHalves

open Set
open ThinPartNativeHalfspaces ThinPartFanMeasure CutMeshTriangleBoundary
open HyperellipticMidpoint CutMeshEqualityPantsNativeMidpoint
open scoped UpperHalfPlane

private theorem affine_injective {p q : ℍ} (h : p ≠ q) :
    Function.Injective (fun t : ℝ => (1 - t) • coordinates p + t • coordinates q) := by
  intro s t he
  change (1 - s) • coordinates p + s • coordinates q =
    (1 - t) • coordinates p + t • coordinates q at he
  rw [← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module] at he
  exact AffineMap.lineMap_injective ℝ (coordinates_injective.ne h) he

private theorem left_affine (p q : ℍ) {t : ℝ}
    (hm : coordinates (midpoint p q) = (1 - t) • coordinates p + t • coordinates q) (s : ℝ) :
    (1 - s) • coordinates p + s • coordinates (midpoint p q) =
      (1 - s * t) • coordinates p + (s * t) • coordinates q := by
  rw [hm]
  apply Prod.ext <;> dsimp <;> ring

private theorem right_affine (p q : ℍ) {t : ℝ}
    (hm : coordinates (midpoint p q) = (1 - t) • coordinates p + t • coordinates q) (s : ℝ) :
    (1 - s) • coordinates (midpoint p q) + s • coordinates q =
      (1 - (t + s * (1 - t))) • coordinates p + (t + s * (1 - t)) • coordinates q := by
  rw [hm]
  apply Prod.ext <;> dsimp <;> ring

theorem openSpoke_reverse (p q : ℍ) : openSpoke p q = openSpoke q p := by
  unfold openSpoke
  rw [openSegment_symm ℝ (coordinates p) (coordinates q)]

theorem midpoint_ne_ends {p q : ℍ} (h : p ≠ q) :
    p ≠ midpoint p q ∧ midpoint p q ≠ q := by
  obtain ⟨t, ht, ht', hm⟩ := midpoint_affine p q
  constructor
  · intro he
    have hc : (1 - (0 : ℝ)) • coordinates p + (0 : ℝ) • coordinates q =
        (1 - t) • coordinates p + t • coordinates q := by
      simpa only [sub_zero, one_smul, zero_smul, add_zero, ← he] using hm
    exact ht.ne' (affine_injective h hc).symm
  · intro he
    have hc : (1 - t) • coordinates p + t • coordinates q =
        (1 - (1 : ℝ)) • coordinates p + (1 : ℝ) • coordinates q := by
      simpa only [sub_self, zero_smul, zero_add, one_smul, he] using hm.symm
    exact ht'.ne (affine_injective h hc)

private theorem open_left_parameters {p q w : ℍ} {t : ℝ} (ht : 0 < t)
    (hm : coordinates (midpoint p q) = (1 - t) • coordinates p + t • coordinates q)
    (hw : w ∈ openSpoke p (midpoint p q)) :
    ∃ r : ℝ, 0 < r ∧ r < t ∧ coordinates w = (1 - r) • coordinates p + r • coordinates q := by
  change coordinates w ∈ openSegment ℝ (coordinates p) (coordinates (midpoint p q)) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨s, hs, hsw⟩ := hw
  exact ⟨s * t, mul_pos hs.1 ht, mul_lt_of_lt_one_left ht hs.2,
    hsw.symm.trans (left_affine p q hm s)⟩

private theorem closed_right_parameters {p q w : ℍ} {t : ℝ} (ht : t < 1)
    (hm : coordinates (midpoint p q) = (1 - t) • coordinates p + t • coordinates q)
    (hw : w ∈ spoke (midpoint p q) q) :
    ∃ r : ℝ, t ≤ r ∧ coordinates w = (1 - r) • coordinates p + r • coordinates q := by
  obtain ⟨s, hs, _, he⟩ := hw
  exact ⟨t + s * (1 - t), le_add_of_nonneg_right (mul_nonneg hs (sub_pos.mpr ht).le),
    he.trans (right_affine p q hm s)⟩

theorem open_left_subset (p q : ℍ) : openSpoke p (midpoint p q) ⊆ openSpoke p q := by
  intro w hw
  obtain ⟨t, ht, ht', hm⟩ := midpoint_affine p q
  obtain ⟨r, hr, hr', he⟩ := open_left_parameters ht hm hw
  change coordinates w ∈ openSegment ℝ (coordinates p) (coordinates q)
  rw [openSegment_eq_image]
  exact ⟨r, ⟨hr, hr'.trans ht'⟩, he.symm⟩

theorem open_right_subset (p q : ℍ) : openSpoke (midpoint p q) q ⊆ openSpoke p q := by
  rw [openSpoke_reverse (midpoint p q) q, openSpoke_reverse p q, midpoint_comm p q]
  exact open_left_subset q p

theorem open_left_disjoint_closed_right {p q : ℍ} (h : p ≠ q) :
    Disjoint (openSpoke p (midpoint p q)) (spoke (midpoint p q) q) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨t, ht, ht', hm⟩ := midpoint_affine p q
  obtain ⟨r, _, hr, he⟩ := open_left_parameters ht hm hw
  obtain ⟨s, hs, he'⟩ := closed_right_parameters ht' hm hw'
  have hrs := affine_injective h (he.symm.trans he')
  exact (not_lt_of_ge hs) (hrs ▸ hr)

theorem open_right_disjoint_closed_left {p q : ℍ} (h : p ≠ q) :
    Disjoint (openSpoke (midpoint p q) q) (spoke p (midpoint p q)) := by
  rw [openSpoke_reverse (midpoint p q) q, spoke_symm p (midpoint p q), midpoint_comm p q]
  exact open_left_disjoint_closed_right h.symm

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSpokeHalves

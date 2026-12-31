/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorMarkedOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.OverlapBands

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open HyperellipticQuotientG9SeparatorCrossingPair
open HyperellipticQuotientG9SeparatorCenteredCylinder HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorMarkedOverlap
open scoped UpperHalfPlane unitInterval

/-- Affine coordinates with the two endpoints of the signed interval. -/
def radial (r : ℝ) (hr : 0 < r) : unitInterval ≃ₜ Icc (-r) r where
  toFun t := ⟨-r + (2 * r) * t.val, by
    have h₀ := mul_nonneg (show 0 ≤ 2 * r by positivity) t.property.1
    have h₁ := mul_le_mul_of_nonneg_left t.property.2 (show 0 ≤ 2 * r by positivity)
    exact ⟨by linarith, by linarith⟩⟩
  invFun u := ⟨(u.val + r) / (2 * r), by
    have h := u.property
    have hpos : 0 < 2 * r := by positivity
    exact ⟨div_nonneg (by linarith [h.1]) hpos.le,
      (div_le_iff₀ hpos).mpr (by linarith [h.2])⟩⟩
  left_inv t := by
    apply Subtype.ext
    change (-r + (2 * r) * t.val + r) / (2 * r) = t.val
    have h : 0 < 2 * r := by positivity
    apply (div_eq_iff h.ne').mpr
    rw [mul_comm t.val]
    ring
  right_inv u := by
    apply Subtype.ext
    change -r + (2 * r) * ((u.val + r) / (2 * r)) = u.val
    rw [mul_div_cancel₀ _ (show 0 < 2 * r by positivity).ne']
    ring
  continuous_toFun := (continuous_const.add (continuous_const.mul continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal.add continuous_const).div_const _).subtype_mk _

variable {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}

/-- The simultaneous collar rectangle with both coordinates normalized. -/
def squarePoint (O : MarkedOverlap P U) (w : unitInterval × unitInterval) :
    rectangle O.r O.s :=
  ⟨((radial O.r O.positive_r w.1).val, (radial O.s O.positive_s w.2).val),
    (radial O.r O.positive_r w.1).property, (radial O.s O.positive_s w.2).property⟩

theorem squarePoint_bijective (O : MarkedOverlap P U) : Function.Bijective (squarePoint O) := by
  constructor
  · intro w v he
    have hp := congrArg Subtype.val he
    exact Prod.ext ((radial O.r O.positive_r).injective (Subtype.ext (congrArg Prod.fst hp)))
      ((radial O.s O.positive_s).injective (Subtype.ext (congrArg Prod.snd hp)))
  · intro v
    refine ⟨((radial O.r O.positive_r).symm ⟨v.val.1, v.property.1⟩,
      (radial O.s O.positive_s).symm ⟨v.val.2, v.property.2⟩), Subtype.ext ?_⟩
    apply Prod.ext
    · exact congrArg Subtype.val ((radial O.r O.positive_r).apply_symm_apply ⟨v.val.1, v.property.1⟩)
    · exact congrArg Subtype.val ((radial O.s O.positive_s).apply_symm_apply ⟨v.val.2, v.property.2⟩)

/-- This square parametrizes the full overlap of the two actual bands. -/
def patch (O : MarkedOverlap P U) : C(unitInterval × unitInterval, X.val.carrier) :=
  ⟨fun w => O.map (squarePoint O w), O.embedded.continuous.comp
    ((((continuous_subtypeVal.comp (radial O.r O.positive_r).continuous).comp continuous_fst).prodMk
      ((continuous_subtypeVal.comp (radial O.s O.positive_s).continuous).comp continuous_snd)).subtype_mk _)⟩

theorem patch_injective (O : MarkedOverlap P U) : Function.Injective (patch O) :=
  O.embedded.injective.comp (squarePoint_bijective O).1

theorem patch_range (O : MarkedOverlap P U) :
    range (patch O) = band O.first O.r ∩ band O.second O.s := by
  rw [← O.overlap]
  change range (O.map ∘ squarePoint O) = range O.map
  exact (squarePoint_bijective O).2.range_comp O.map

/-- A cylinder over the first coordinate of a marked square, with
the overlap into that cylinder preserving the transverse parameter. -/
structure AlignedBand {Y : Type*} [TopologicalSpace Y] (A : Set Y)
    (q : C(unitInterval × unitInterval, Y)) where
  chart : unitInterval × UnitAddCircle ≃ₜ A
  inside : ∀ w, q w ∈ A
  transverse : ∀ w, (chart.symm ⟨q w, inside w⟩).1 = w.1

private theorem exists_aligned_band {c : SimpleGeodesic X.val} {z : ℍ}
    (C : CenteredCylinder c z) {r : ℝ} (hr : 0 < r) (hrw : r < C.width)
    (q : C(unitInterval × unitInterval, X.val.carrier)) (hi : ∀ w, q w ∈ band C r)
    (hc : ∀ w p, C.map p = q w → (C.width / 2) * p.1.val = (radial r hr w.1).val) :
    Nonempty (AlignedBand (band C r) q) := by
  obtain ⟨E, hE⟩ := exists_band_parametrization C hrw
  let B := ((radial r hr).prodCongr (Homeomorph.refl UnitAddCircle)).trans E
  refine ⟨⟨B, hi, fun w => ?_⟩⟩
  let p := B.symm ⟨q w, hi w⟩
  obtain ⟨v, hv, _, he⟩ := hE (radial r hr p.1, p.2)
  have he' : C.map v = q w := he.symm.trans
    (congrArg Subtype.val (B.apply_symm_apply ⟨q w, hi w⟩))
  exact (radial r hr).injective (Subtype.ext (hv.symm.trans (hc w v he')))

def swappedPatch (O : MarkedOverlap P U) : C(unitInterval × unitInterval, X.val.carrier) :=
  ⟨fun w => patch O (w.2, w.1), (patch O).continuous.comp (continuous_snd.prodMk continuous_fst)⟩

theorem swappedPatch_injective (O : MarkedOverlap P U) : Function.Injective (swappedPatch O) :=
  by
    intro w v he
    have h := patch_injective O (show patch O (w.2, w.1) = patch O (v.2, v.1) from he)
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem exists_first_aligned_band (O : MarkedOverlap P U) :
    Nonempty (AlignedBand (band O.first O.r) (patch O)) :=
  exists_aligned_band O.first O.positive_r O.narrow_r (patch O)
    (fun w => ((patch_range O).subset (mem_range_self w)).1)
    (fun w p hp => O.first_coordinate (squarePoint O w) p hp)

theorem exists_second_aligned_band (O : MarkedOverlap P U) :
    Nonempty (AlignedBand (band O.second O.s) (swappedPatch O)) :=
  exists_aligned_band O.second O.positive_s O.narrow_s (swappedPatch O)
    (fun w => ((patch_range O).subset (mem_range_self (w.2, w.1))).2)
    (fun w p hp => O.second_coordinate (squarePoint O (w.2, w.1)) p hp)

end Bolza.PeakMarkedChart.OverlapBands

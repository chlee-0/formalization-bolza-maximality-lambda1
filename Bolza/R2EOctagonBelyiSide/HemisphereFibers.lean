/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Hemisphere
public import Bolza.R2EOctagonBelyiSide.SectorQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The signed hemispheres realize exactly the triangle orbit equivalence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.HemisphereFibers

open Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Hemisphere
open Bolza.R2EOctagonBelyiSide.SectorDisk
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (sector_orbit_iff_mirror)
open Bolza.R2EOctagonBelyiSide.SectorQuotient (sectorProjection)
open Bolza.R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_im)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.SphereMarking (Ambient Sphere)

private theorem equal_height_opposite {z w : doubledSector}
    (hx : (w : ℍ).re = -(z : ℍ).re) (hne : (z : ℍ).re ≠ 0)
    (hd : toDisk z = toDisk w) (hh : signedHeight z = signedHeight w) :
    height (toDisk z) = 0 := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hw : 0 ≤ (w : ℍ).re := by rw [hx]; linarith only [hn]
    rw [signedHeight_of_nonpos hn.le, signedHeight_of_nonneg hw, ← hd] at hh
    linarith only [hh]
  · have hw : (w : ℍ).re ≤ 0 := by rw [hx]; linarith only [hp]
    rw [signedHeight_of_nonneg hp.le, signedHeight_of_nonpos hw, ← hd] at hh
    linarith only [hh]

theorem point_eq_iff_projection_eq (z w : doubledSector) :
    point z = point w ↔ sectorProjection z = sectorProjection w := by
  constructor
  · intro he
    have hd : toDisk z = toDisk w := by
      apply Subtype.ext
      apply Complex.ext
      · simpa only [point_re] using congrArg (fun q : Sphere => (q : Ambient) 0) he
      · simpa only [point_im] using congrArg (fun q : Sphere => (q : Ambient) 1) he
    have hh : signedHeight z = signedHeight w := by
      simpa only [point_height] using congrArg (fun q : Sphere => (q : Ambient) 2) he
    apply (sector_orbit_iff_mirror z.property w.property).mpr
    rcases (toDisk_eq_iff z w).mp hd with hzw | hzw
    · exact Or.inl hzw
    · by_cases hz : (z : ℍ).re = 0
      · have hm : mirror (z : ℍ) = (z : ℍ) := by
          apply UpperHalfPlane.ext_re_im
          · rw [mirror_re, hz, neg_zero]
          · rfl
        exact Or.inl (hm.symm.trans hzw)
      · have hx : (w : ℍ).re = -(z : ℍ).re := by rw [← hzw, mirror_re]
        have h0 := equal_height_opposite hx hz hd hh
        have hb := (toDisk_circle_iff z).mp ((height_zero_iff (toDisk z)).mp h0)
        exact Or.inr ⟨hb.resolve_left hz, hzw⟩
  · intro he
    rcases (sector_orbit_iff_mirror z.property w.property).mp he with hzw | ⟨hb, hzw⟩
    · exact congrArg point (Subtype.ext hzw)
    · have hd := (toDisk_eq_iff z w).mpr (Or.inr hzw)
      have hz := (height_zero_iff (toDisk z)).mpr ((toDisk_circle_iff z).mpr (Or.inr hb))
      have hw : height (toDisk w) = 0 := by rw [← hd]; exact hz
      apply point_eq_of_coords
      · rw [hd, point_re]
      · rw [hd, point_im]
      · rw [point_height, signedHeight_eq_zero_of_height_eq_zero hz,
          signedHeight_eq_zero_of_height_eq_zero hw]

private theorem sphere_sum (q : Sphere) :
    (q : Ambient) 0 ^ 2 + (q : Ambient) 1 ^ 2 + (q : Ambient) 2 ^ 2 = 1 := by
  have hh := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp q.property)
  simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] using hh

theorem point_surjective : Function.Surjective point := by
  intro q
  let w : ℂ := ⟨(q : Ambient) 0, (q : Ambient) 1⟩
  have hs : ‖w‖ ^ 2 + (q : Ambient) 2 ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [w, pow_two] using sphere_sum q
  have hW : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ (1 : ℝ) :=
      (le_add_of_nonneg_right (sq_nonneg ((q : Ambient) 2))).trans_eq hs
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [one_pow] using hsq
  let d : closedBall (0 : ℂ) 1 := ⟨w, mem_closedBall_zero_iff.mpr hW⟩
  have hH : height d = |(q : Ambient) 2| := by
    apply (sq_eq_sq₀ (height_nonneg d) (abs_nonneg _)).mp
    rw [height_sq, sq_abs]
    change 1 - ‖w‖ ^ 2 = (q : Ambient) 2 ^ 2
    linarith only [hs]
  have hlift : ∃ z : doubledSector, toDisk z = d ∧ signedHeight z = (q : Ambient) 2 := by
    by_cases hq : 0 ≤ (q : Ambient) 2
    · obtain ⟨z, hz, he⟩ := toDisk_has_positive_lift d
      exact ⟨z, he, by rw [signedHeight_of_nonneg hz, he, hH, abs_of_nonneg hq]⟩
    · obtain ⟨z, hz, he⟩ := toDisk_has_negative_lift d
      exact ⟨z, he, by
        rw [signedHeight_of_nonpos hz, he, hH, abs_of_nonpos (lt_of_not_ge hq).le, neg_neg]⟩
  obtain ⟨z, hz, hH'⟩ := hlift
  exact ⟨z, point_eq_of_coords (by rw [hz] <;> rfl) (by rw [hz] <;> rfl) hH'⟩

end Bolza.R2EOctagonBelyiSide.HemisphereFibers

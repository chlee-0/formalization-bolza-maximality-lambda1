/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTraceLemmasLineChord
public import Bolza.ThinPartFanTriangles
import Bolza.PaperSkeleton.ClosedGeodesicsVertical

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SpokeIsometry

open Set
open scoped UpperHalfPlane
open Bolza.ThinPartFanMeasure (spoke spoke_eq_range)
open Bolza.ThinPartFermi (lift axis_distance)
open Bolza.PaperSkeleton.ClosedGeodesicsVertical (pair_normalization)
open Bolza.PeakTraceLemmasLineChord (chord_eq_line_segment)

/-- Affine spokes are geodesic intervals and are carried to the
corresponding intervals by a native isometry. -/
theorem image_spoke (e : ℍ ≃ᵢ ℍ) (p q : ℍ) :
    e '' spoke p q = spoke (e p) (e q) := by
  by_cases he : p = q
  · subst q
    -- A degenerate spoke is the constant affine interval.
    have hs (z : ℍ) : spoke z z = {z} := by
      rw [spoke_eq_range]
      have hconst (t : unitInterval) :
          Bolza.ThinPartNativeHalfspaces.pathPoint z z t = z := by
        apply Bolza.ThinPartNativeHalfspaces.coordinates_injective
        rw [Bolza.ThinPartNativeHalfspaces.coordinates_pathPoint, ← add_smul,
          sub_add_cancel, one_smul]
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        exact mem_singleton_iff.mpr (hconst t)
      · rintro rfl
        exact ⟨0, hconst 0⟩
    rw [hs, hs, image_singleton]
  · let d := dist p q
    have hd : 0 < d := dist_pos.mpr he
    obtain ⟨k, hp, hq⟩ := pair_normalization 1 d one_pos hd p q (by rw [one_mul])
    let G (t : ℝ) := k (lift 1 (0, t))
    have hG : Isometry G := Isometry.of_dist_eq fun s t => by
      change dist (k (lift 1 (0, s))) (k (lift 1 (0, t))) = dist s t
      rw [k.dist_eq, axis_distance, one_mul, Real.dist_eq]
    change G 0 = p at hp
    change G d = q at hq
    rw [← hp, ← hq, spoke_eq_range, chord_eq_line_segment G hG hd.le,
      image_image, spoke_eq_range]
    exact (chord_eq_line_segment (e ∘ G) (e.isometry.comp hG) hd.le).symm

end Bolza.PeakTriple.SpokeIsometry

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.DoubleAtlasCuffDistance
import Bolza.HyperbolicPolygons.FanCoordinates
import Bolza.ThinPartFanTriangles
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.DevelopedSeam

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPolygons.FanCoordinates (score_on_spoke)
open HyperbolicPants.Gluing
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThetaFamily.DoubleAtlasCuffDistance ThetaFamily.DoubleAtlasSeamDistance
open ThinPartFanMeasure (spoke)
open ThinPartNativeHalfspaces (coordinates coordinates_injective)
open ThinPartFanTriangles (pair_ordered_line model_affine_spoke)
open private spoke_in_halfPlane from Bolza.ThetaFamily.DoubleAtlasCuffDistance

/-- The segment between opposite sheets, developed through a chosen seam,
crosses the actual closed seam side. -/
theorem exists_spoke_crossing_seam_side (H : RightAngledHexagon) (i : Fin 3)
    (p q : Piece H) :
    ∃ w ∈ H.side (seamIndex i),
      w ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val) ∧
      dist p.val w + dist w (reflect (H.line (seamIndex i)) q.val) =
        dist p.val (reflect (H.line (seamIndex i)) q.val) := by
  let j := cuffIndex i
  let L := H.line (seamIndex i)
  let q' := reflect L q.val
  have hs : 0 ≤ form (coord q') L.outward := by
    change 0 ≤ form (coord (reflect L q.val)) L.outward
    rw [reflect_form]
    exact neg_nonneg.mpr (mem_iInter.mp q.property (seamIndex i))
  obtain ⟨w, hw, hspoke, hsum⟩ := exists_crossing_on_spoke L p.val q'
    (mem_iInter.mp p.property (seamIndex i)) hs
  have hA : w ∈ (H.line j).halfPlane :=
    spoke_in_halfPlane _ (mem_iInter.mp p.property j)
      (reflect_perp_halfPlane L _ (H.right_angle j) (mem_iInter.mp q.property j)) hspoke
  have hperp : (H.line (j + 1 + 1)).Perpendicular L :=
    (form_comm _ _).trans (H.right_angle (j + 1))
  have hB : w ∈ (H.line (j + 1 + 1)).halfPlane :=
    spoke_in_halfPlane _ (mem_iInter.mp p.property (j + 1 + 1))
      (reflect_perp_halfPlane L _ hperp (mem_iInter.mp q.property (j + 1 + 1))) hspoke
  exact ⟨w, mem_side_of_adjacent_halfPlanes H j hw hA hB, hspoke, hsum⟩

/-- Orient and translate an arclength line so it starts at the first fold
and reaches the second fold at the distance between them. -/
theorem exists_arclength_line (p q : ℍ) :
    ∃ F : ℝ → ℍ, Isometry F ∧ F 0 = p ∧ F (dist p q) = q ∧
      ∀ u : unitInterval, F (dist p q * u) ∈ spoke p q := by
  obtain ⟨G, s, t, hG, _, hs, ht, _, ho⟩ := pair_ordered_line p q
  have hd : dist p q = |s - t| := by rw [← hs, ← ht, hG.dist_eq, Real.dist_eq]
  by_cases hst : s ≤ t
  · have hd' : dist p q = t - s := by
      rw [hd, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    refine ⟨fun x => G (s + x), Isometry.of_dist_eq (fun x y => ?_), by simpa using hs, ?_, ?_⟩
    · rw [hG.dist_eq, Real.dist_eq, Real.dist_eq]
      ring_nf
    · change G (s + dist p q) = q
      rw [hd', show s + (t - s) = t by ring, ht]
    · intro u
      change G (s + dist p q * (u : ℝ)) ∈ spoke p q
      rw [hd', show s + (t - s) * (u : ℝ) = (1 - (u : ℝ)) * s + (u : ℝ) * t by ring,
        ← hs, ← ht]
      exact model_affine_spoke G ho s t u u.property.1 u.property.2
  · have hd' : dist p q = s - t := by
      rw [hd, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hst))]
    refine ⟨fun x => G (s - x), Isometry.of_dist_eq (fun x y => ?_), by simpa using hs, ?_, ?_⟩
    · rw [hG.dist_eq, Real.dist_eq, Real.dist_eq,
        show s - x - (s - y) = -(x - y) by ring, abs_neg]
    · change G (s - dist p q) = q
      rw [hd', show s - (s - t) = t by ring, ht]
    · intro u
      change G (s - dist p q * (u : ℝ)) ∈ spoke p q
      rw [hd', show s - (s - t) * (u : ℝ) = (1 - (u : ℝ)) * s + (u : ℝ) * t by ring,
        ← hs, ← ht]
      exact model_affine_spoke G ho s t u u.property.1 u.property.2

/-- An interior spoke point is strictly inside a supporting line whenever
both endpoints lie in its closed half-plane and one lies strictly inside. -/
theorem affineScore_lt_zero_on_open_spoke (L : GeodesicLine) {p q z : ℍ}
    (hp : affineScore L (coordinates p) ≤ 0) (hq : affineScore L (coordinates q) ≤ 0)
    (hstrict : affineScore L (coordinates p) < 0 ∨ affineScore L (coordinates q) < 0)
    (hz : z ∈ spoke p q) (hzp : z ≠ p) (hzq : z ≠ q) :
    affineScore L (coordinates z) < 0 := by
  obtain ⟨t, ht₀, ht₁, hcoord⟩ := hz
  have ht : 0 < t := lt_of_le_of_ne ht₀ (fun he =>
    hzp (coordinates_injective (by simpa [← he] using hcoord)))
  have hrest : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht₁ fun he =>
    hzq (coordinates_injective (by simpa [he] using hcoord)))
  rw [score_on_spoke L hcoord]
  rcases hstrict with hp' | hq'
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hrest hp')
      (mul_nonpos_of_nonneg_of_nonpos ht.le hq)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hrest.le hp)
      (mul_neg_of_pos_of_neg ht hq')

end Bolza.PaperSkeleton.ShortestMatching.DevelopedSeam

#print axioms Bolza.PaperSkeleton.ShortestMatching.DevelopedSeam.exists_spoke_crossing_seam_side
#print axioms Bolza.PaperSkeleton.ShortestMatching.DevelopedSeam.exists_arclength_line

#print axioms Bolza.PaperSkeleton.ShortestMatching.DevelopedSeam.affineScore_lt_zero_on_open_spoke

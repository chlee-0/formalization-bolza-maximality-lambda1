/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.ThinPartFanTriangles
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentRealize

open PaperSkeleton.Model HyperellipticQuotientMetric HyperellipticQuotientSegment
open HyperellipticQuotientSegmentCover
open scoped UpperHalfPlane

/-- A native minimizing segment with its actual full line in the cover.
The first endpoint can be lifted at an arbitrarily prescribed representative. -/
theorem exists_developed_minimizingSegment (X : Surface) (a b : X.carrier)
    (z : ℍ) (hza : X.projection z = a) :
    ∃ (S : MinimizingSegment X a b) (G : ℝ → ℍ) (s u : ℝ),
      Isometry G ∧ G s = z ∧
      ∀ t : unitInterval, S.path t = X.projection (G (s + (u - s) * (t : ℝ))) := by
  letI := intrinsicFiniteMetric X
  obtain ⟨w, hwb, hw⟩ := exists_closest_lift X z b
  obtain ⟨G, s, u, hG, _, hs, hu, _, _⟩ := ThinPartFanTriangles.pair_ordered_line z w
  let p : Path a b :=
    { toFun := fun t => X.projection (G (s + (u - s) * (t : ℝ)))
      continuous_toFun := (PaperSkeleton.ClosedGeodesicsLoops.projection_continuous X).comp
        (hG.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtypeVal)))
      source' := by
        change X.projection (G (s + (u - s) * 0)) = a
        simpa only [mul_zero, add_zero, hs] using hza
      target' := by
        change X.projection (G (s + (u - s) * 1)) = b
        rw [show s + (u - s) * 1 = u by ring, hu, hwb] }
  have hlength : |u - s| = dist a b := by
    rw [← hza, hw, ← hs, ← hu, hG.dist_eq, Real.dist_eq, abs_sub_comm]
  have hbound (t v : unitInterval) : dist (p t) (p v) ≤ dist a b * |(t : ℝ) - v| := by
    change dist (X.projection (G (s + (u - s) * (t : ℝ))))
      (X.projection (G (s + (u - s) * (v : ℝ)))) ≤ _
    refine (projection_dist_le X _ _).trans_eq ?_
    rw [hG.dist_eq, Real.dist_eq,
      show s + (u - s) * (t : ℝ) - (s + (u - s) * (v : ℝ)) =
        (u - s) * ((t : ℝ) - v) by ring, abs_mul, hlength]
  have hpbound : ∀ t v : unitInterval,
      dist (p t) (p v) ≤ dist (p 0) (p 1) * |(t : ℝ) - v| := by
    intro t v
    simpa only [p.source, p.target] using hbound t v
  have hparam : ∀ t v : unitInterval,
      dist (p t) (p v) = dist a b * |(t : ℝ) - v| := by
    simpa only [p.source, p.target] using dist_eq_of_endpoint_bounds p hpbound
  exact ⟨⟨p, hparam⟩, G, s, u, hG, hs, fun _ => rfl⟩

theorem exists_minimizingSegment (X : Surface) (a b : X.carrier) :
    Nonempty (MinimizingSegment X a b) := by
  obtain ⟨z, hza⟩ := projection_surjective X a
  obtain ⟨S, _⟩ := exists_developed_minimizingSegment X a b z hza
  exact ⟨S⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentRealize

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.Segments
open Set
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon Gluing ThinPartFanTriangles ThinPartFanMeasure

/-- The native segment at constant speed on the unit interval. -/
theorem exists_segment (p q : ℍ) :
    ∃ f : unitInterval → ℍ, f 0 = p ∧ f 1 = q ∧
      (∀ t, f t ∈ spoke p q) ∧
      ∀ t u, dist (f t) (f u) = dist p q * |(t : ℝ) - u| := by
  obtain ⟨G, a, b, hG, _, hA, hB, _, ho⟩ := pair_ordered_line p q
  refine ⟨fun t => G ((1 - (t : ℝ)) * a + t * b), ?_, ?_, ?_, ?_⟩
  · simpa using hA
  · simpa using hB
  · intro t
    rw [← hA, ← hB]
    exact model_affine_spoke G ho a b t t.property.1 t.property.2
  · intro t u
    rw [hG.dist_eq, ← hA, ← hB, hG.dist_eq, Real.dist_eq, Real.dist_eq]
    have he : (1 - (t : ℝ)) * a + t * b - ((1 - (u : ℝ)) * a + u * b) =
        (b - a) * ((t : ℝ) - u) := by ring
    rw [he, abs_mul, abs_sub_comm b a]

/-- An arclength segment in the closed half-plane intersection. -/
def segmentPoint (H : RightAngledHexagon) (p q : Piece H) (t : unitInterval) : Piece H :=
  let f := (exists_segment p.val q.val).choose
  ⟨f t, spoke_subset_region H p.property q.property
    ((exists_segment p.val q.val).choose_spec.2.2.1 t)⟩

theorem segmentPoint_zero (H : RightAngledHexagon) (p q : Piece H) :
    segmentPoint H p q 0 = p :=
  Subtype.ext (exists_segment p.val q.val).choose_spec.1

theorem segmentPoint_one (H : RightAngledHexagon) (p q : Piece H) :
    segmentPoint H p q 1 = q :=
  Subtype.ext (exists_segment p.val q.val).choose_spec.2.1

theorem segmentPoint_mem (H : RightAngledHexagon) (p q : Piece H) (t : unitInterval) :
    (segmentPoint H p q t).val ∈ spoke p.val q.val :=
  (exists_segment p.val q.val).choose_spec.2.2.1 t

theorem segmentPoint_dist (H : RightAngledHexagon) (p q : Piece H) (t u : unitInterval) :
    dist (segmentPoint H p q t) (segmentPoint H p q u) =
      dist p q * |(t : ℝ) - u| :=
  (exists_segment p.val q.val).choose_spec.2.2.2 t u

theorem segmentPoint_continuous (H : RightAngledHexagon) (p q : Piece H) :
    Continuous (segmentPoint H p q) := by
  let K : NNReal := ⟨dist p q, dist_nonneg⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro t u
  rw [segmentPoint_dist]
  exact le_rfl

end Bolza.HyperbolicPants.Segments

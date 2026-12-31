/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryContacts
public import Bolza.ThinPartTriangleSquare
import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshFanDeterminant

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletChambers CutTopologyPolygonBoundary
open CutTopologyBoundaryContacts CutTopologyActiveFaces
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartTriangleSquare
open scoped UpperHalfPlane

private theorem positive_at_interior {K : Set Plane} {z : Plane} (hz : z ∈ interior K)
    {a b d : ℝ} (hn : a ≠ 0 ∨ b ≠ 0) (hs : ∀ p ∈ K, 0 ≤ a * p.1 + b * p.2 + d) :
    0 < a * z.1 + b * z.2 + d := by
  apply lt_of_le_of_ne (hs z (interior_subset hz))
  intro h
  let f (t : ℝ) : Plane := z - t • (a, b)
  have hf : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
  have hzero : (0 : ℝ) ∈ f ⁻¹' interior K := by
    change f 0 ∈ interior K
    simpa only [f, zero_smul, sub_zero] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hf) 0 hzero
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hbad := hs (f (δ / 2)) (interior_subset (hball ht))
  have he : a * (f (δ / 2)).1 + b * (f (δ / 2)).2 + d =
      (a * z.1 + b * z.2 + d) - (δ / 2) * (a ^ 2 + b ^ 2) := by
    simp only [f, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hsq : 0 < a ^ 2 + b ^ 2 := by
    rcases hn with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  rw [he, ← h, zero_sub] at hbad
  exact (not_le_of_gt (mul_pos (half_pos hδ) hsq)) (neg_nonneg.mp hbad)

private theorem determinant_ne_of_support {z p q : ℍ} {a b d : ℝ}
    (hpq : p ≠ q)
    (hp : a * (coordinates p).1 + b * (coordinates p).2 + d = 0)
    (hq : a * (coordinates q).1 + b * (coordinates q).2 + d = 0)
    (hz : 0 < a * (coordinates z).1 + b * (coordinates z).2 + d) :
    determinant z p q ≠ 0 := by
  let P := coordinates p - coordinates z
  let Q := coordinates q - coordinates z
  let s := -(a * (coordinates z).1 + b * (coordinates z).2 + d)
  have hP : a * P.1 + b * P.2 = s := by
    change a * ((coordinates p).1 - (coordinates z).1) +
      b * ((coordinates p).2 - (coordinates z).2) =
        -(a * (coordinates z).1 + b * (coordinates z).2 + d)
    linear_combination hp
  have hQ : a * Q.1 + b * Q.2 = s := by
    change a * ((coordinates q).1 - (coordinates z).1) +
      b * ((coordinates q).2 - (coordinates z).2) =
        -(a * (coordinates z).1 + b * (coordinates z).2 + d)
    linear_combination hq
  have hs : s ≠ 0 := (neg_lt_zero.mpr hz).ne
  intro hd
  change P.1 * Q.2 - P.2 * Q.1 = 0 at hd
  have h₁ : s * (P.1 - Q.1) = 0 := by
    linear_combination Q.1 * hP - P.1 * hQ + b * hd
  have h₂ : s * (P.2 - Q.2) = 0 := by
    linear_combination Q.2 * hP - P.2 * hQ - a * hd
  have he : P = Q := Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hs))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hs))
  apply hpq
  apply coordinates_injective
  simpa only [P, Q, sub_add_cancel] using
    congrArg (fun u : Plane => u + coordinates z) he

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- The two ends of a marked frontier segment lie on a support whose
score is strictly positive at the interior fan center. -/
theorem determinant_ne_of_frontier_segment {z p q : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) (hz' : coordinates z ∈ interior (weakRegion A x z))
    (hpq : p ≠ q)
    (hF : segment ℝ (coordinates p) (coordinates q) ⊆ frontier (weakRegion A x z)) :
    determinant z p q ≠ 0 := by
  let u := (1 - (1 / 2 : ℝ)) • coordinates p + (1 / 2 : ℝ) • coordinates q
  have hu : u ∈ openSegment ℝ (coordinates p) (coordinates q) := by
    rw [openSegment_eq_image]
    exact ⟨1 / 2, by norm_num [mem_Ioo], rfl⟩
  obtain ⟨a, b, d, hn, hzero, hs⟩ := exists_weakRegion_support hz
    (hF (openSegment_subset_segment ℝ _ _ hu))
  have hreg : segment ℝ (coordinates p) (coordinates q) ⊆ weakRegion A x z := by
    intro r hr
    exact (weakRegion_closed A x z).closure_eq ▸ frontier_subset_closure (hF hr)
  obtain ⟨hp, hq⟩ := endpoints_on_support
    (hs _ (hreg (left_mem_segment ℝ _ _))) (hs _ (hreg (right_mem_segment ℝ _ _))) hu hzero
  exact determinant_ne_of_support hpq hp hq (positive_at_interior hz' hn hs)

end Bolza.PaperSkeleton.BersDraft.CutMeshFanDeterminant

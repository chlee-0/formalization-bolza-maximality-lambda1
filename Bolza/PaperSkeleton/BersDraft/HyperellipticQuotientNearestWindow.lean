/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineWindow
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientNearestWindow

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientCrossing
open HyperellipticQuotientMetric HyperellipticQuotientSegment HyperellipticQuotientSegmentArc
open HyperellipticQuotientLineWindow Set
open scoped UpperHalfPlane

variable {X : GenusTwo}

private theorem affine_parameter_surjective (L t r : ℝ) (hL : 0 < L)
    (hr : r ∈ Icc (L * (0 - t)) (L * (1 - t))) :
    ∃ u : unitInterval, L * ((u : ℝ) - t) = r := by
  have h₀ : 0 ≤ r / L + t := by
    have he : 0 - t ≤ r / L := (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hr.1)
    linarith
  have h₁ : r / L + t ≤ 1 := by
    have he : r / L ≤ 1 - t := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hr.2)
    linarith
  refine ⟨⟨r / L + t, h₀, h₁⟩, ?_⟩
  change L * (r / L + t - t) = r
  rw [add_sub_cancel_right, mul_comm L, div_mul_cancel₀ _ hL.ne']

/-- A nearest segment centered at an interior point has a line window
with exactly its original fixed endpoints. -/
@[no_expose] def nearest_segment_window (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : Nearest h a b) (G : ℝ → ℍ) (t : unitInterval)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    letI := intrinsicFiniteMetric X.val
    (∀ u : unitInterval, S.path u = X.val.projection (G (dist a b * ((u : ℝ) - t)))) →
    LineWindow h (X.val.projection ∘ G) (range S.path) := by
  letI := intrinsicFiniteMetric X.val
  intro hG
  let L := dist a b
  have hL : 0 < L := dist_pos.mpr hab.2.2.1.symm
  refine ⟨L * (0 - (t : ℝ)), L * (1 - (t : ℝ)),
    mul_neg_of_pos_of_neg hL (sub_neg.mpr ht₀), mul_pos hL (sub_pos.mpr ht₁), ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨u, rfl⟩
      have hu : L * ((u : ℝ) - t) ∈ Icc (L * (0 - (t : ℝ))) (L * (1 - (t : ℝ))) :=
        ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right u.property.1 _) hL.le,
          mul_le_mul_of_nonneg_left (sub_le_sub_right u.property.2 _) hL.le⟩
      exact ⟨_, hu, (hG u).symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨u, hu⟩ := affine_parameter_surjective L (t : ℝ) r hL hr
      exact ⟨u, (hG u).trans (congrArg (X.val.projection ∘ G) hu)⟩
  · change X.val.projection (G (dist a b * (0 - (t : ℝ)))) ∈ fixedPoints h
    have he : X.val.projection (G (dist a b * (0 - (t : ℝ)))) = a :=
      (hG 0).symm.trans S.path.source
    rw [he]
    exact hab.1
  · change X.val.projection (G (dist a b * (1 - (t : ℝ)))) ∈ fixedPoints h
    have he : X.val.projection (G (dist a b * (1 - (t : ℝ)))) = b :=
      (hG 1).symm.trans S.path.target
    rw [he]
    exact hab.2.1
  · intro r hr
    obtain ⟨u, hu⟩ := affine_parameter_surjective L (t : ℝ) r hL ⟨hr.1.le, hr.2.le⟩
    have hpos : 0 < (u : ℝ) := by
      have hlt : L * (0 - (t : ℝ)) < L * ((u : ℝ) - t) := hu.symm ▸ hr.1
      have hsub := lt_of_mul_lt_mul_left hlt hL.le
      linarith only [hsub]
    have hlt : (u : ℝ) < 1 := by
      have hlt' : L * ((u : ℝ) - t) < L * (1 - (t : ℝ)) := hu.symm ▸ hr.2
      have hsub := lt_of_mul_lt_mul_left hlt' hL.le
      linarith only [hsub]
    change X.val.projection (G r) ∉ fixedPoints h
    rw [← hu, ← hG u]
    exact nearest_segment_interior_not_fixed h S hab u hpos hlt

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientNearestWindow

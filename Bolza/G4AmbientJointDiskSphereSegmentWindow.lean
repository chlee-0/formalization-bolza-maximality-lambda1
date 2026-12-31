/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskSphereMinimizingArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineWindow
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientNearestWindow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskSphereSegmentWindow

open Set Metric PaperSkeleton.Model
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientMetric
open PaperSkeleton.BersDraft.HyperellipticQuotientSegment
open PaperSkeleton.BersDraft.HyperellipticQuotientLineWindow
open PaperSkeleton.BersDraft.HyperellipticQuotientNearestWindow (affine_parameter_surjective)
open G4AmbientJointDiskSphereMinimizingArc (minimizing_fixed_iff)
open scoped UpperHalfPlane

/-- The centered development of any minimizing segment between two
fixed points gives a window with no interior fixed point. -/
@[no_expose] def minimizingWindow {X : GenusTwo} (h : Hyperelliptic X) {a b : X.val.carrier}
    (S : MinimizingSegment X.val a b) (hab : a ≠ b)
    (ha : a ∈ fixedPoints h) (hb : b ∈ fixedPoints h)
    (G : ℝ → ℍ) (t : unitInterval) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    letI := intrinsicFiniteMetric X.val
    (∀ u : unitInterval, S.path u = X.val.projection (G (dist a b * ((u : ℝ) - t)))) →
    LineWindow h (X.val.projection ∘ G) (range S.path) := by
  letI := intrinsicFiniteMetric X.val
  intro hG
  let L := dist a b
  have hL : 0 < L := dist_pos.mpr hab
  refine ⟨L * (0 - (t : ℝ)), L * (1 - (t : ℝ)), mul_neg_of_pos_of_neg hL (sub_neg.mpr ht₀),
    mul_pos hL (sub_pos.mpr ht₁), ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨L * ((u : ℝ) - t),
        ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right u.property.1 _) hL.le,
          mul_le_mul_of_nonneg_left (sub_le_sub_right u.property.2 _) hL.le⟩, (hG u).symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨u, hu⟩ := affine_parameter_surjective L (t : ℝ) r hL hr
      exact ⟨u, (hG u).trans (congrArg (X.val.projection ∘ G) hu)⟩
  · change X.val.projection (G (dist a b * (0 - (t : ℝ)))) ∈ fixedPoints h
    have he : X.val.projection (G (dist a b * (0 - (t : ℝ)))) = a :=
      (hG 0).symm.trans S.path.source
    rw [he]
    exact ha
  · change X.val.projection (G (dist a b * (1 - (t : ℝ)))) ∈ fixedPoints h
    have he : X.val.projection (G (dist a b * (1 - (t : ℝ)))) = b :=
      (hG 1).symm.trans S.path.target
    rw [he]
    exact hb
  · intro r hr hf
    obtain ⟨u, hu⟩ := affine_parameter_surjective L (t : ℝ) r hL ⟨hr.1.le, hr.2.le⟩
    change X.val.projection (G r) ∈ fixedPoints h at hf
    rw [← hu, ← hG u] at hf
    rcases (minimizing_fixed_iff h S hab ha hb u).mp hf with rfl | rfl
    · exact (ne_of_lt hr.1) hu
    · exact (ne_of_gt hr.2) hu

end Bolza.G4AmbientJointDiskSphereSegmentWindow

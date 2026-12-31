/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegular

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientMetric HyperellipticQuotientOpen
open Metric Set

variable {X : GenusTwo}

/-- On a sufficiently small ball only the distance within this sheet
can attain the minimum in the quotient formula. -/
theorem dist_project_of_mem_small_ball (h : Hyperelliptic X) (x : X.val.carrier) (r : ℝ) :
    letI := intrinsicFiniteMetric X.val
    4 * r ≤ dist x (h.ι x) →
    ∀ y ∈ nativeBall X.val x r, ∀ z ∈ nativeBall X.val x r,
      dist (project h y) (project h z) = dist y z := by
  letI := intrinsicFiniteMetric X.val
  intro hsep y hy z hz
  change dist y x < r at hy
  change dist z x < r at hz
  have hnear := dist_triangle y x z
  rw [dist_comm x z] at hnear
  have hfar := dist_triangle x y (h.ι x)
  have htail := dist_triangle y (h.ι z) (h.ι x)
  rw [dist_comm x y] at hfar
  rw [intrinsic_dist_ι h z x] at htail
  rw [dist_project]
  apply min_eq_left
  linarith only [hsep, hy, hz, hnear, hfar, htail]

/-- The restriction of the orbit projection to one small sheet is an
isometry onto the entire base ball. -/
theorem regular_ball_isometry (h : Hyperelliptic X) (x : X.val.carrier) (r : ℝ) :
    letI := intrinsicFiniteMetric X.val
    4 * r ≤ dist x (h.ι x) →
    ∃ e : nativeBall X.val x r ≃ᵢ ball (project h x) r,
      ∀ y, (e y).val = project h y.val := by
  letI := intrinsicFiniteMetric X.val
  intro hsep
  have himage (q : Space h) :
      q ∈ project h '' nativeBall X.val x r ↔ q ∈ ball (project h x) r :=
    Set.ext_iff.mp (project_image_ball h x r) q
  let f (y : nativeBall X.val x r) : ball (project h x) r :=
    ⟨project h y.val, (himage _).1 (mem_image_of_mem _ y.property)⟩
  have hf : Isometry f := Isometry.of_dist_eq fun y z =>
    dist_project_of_mem_small_ball h x r hsep y.val y.property z.val z.property
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨y, hy, he⟩ := (himage q.val).2 q.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  exact ⟨{ Equiv.ofBijective f ⟨hf.injective, hsurj⟩ with isometry_toFun := hf }, fun _ => rfl⟩

private theorem disjoint_small_balls (h : Hyperelliptic X) (x : X.val.carrier) {r : ℝ} :
    letI := intrinsicFiniteMetric X.val
    0 < r → 4 * r ≤ dist x (h.ι x) →
    Disjoint (nativeBall X.val x r) (nativeBall X.val (h.ι x) r) := by
  letI := intrinsicFiniteMetric X.val
  intro hr hsep
  apply Set.disjoint_left.mpr
  intro y hy hiy
  change dist y x < r at hy
  change dist y (h.ι x) < r at hiy
  have ht := dist_triangle x y (h.ι x)
  rw [dist_comm x y] at ht
  linarith only [hr, hsep, hy, hiy, ht]

/-- Away from the branch values the preimage of a small quotient ball is
two disjoint open balls, each mapped isometrically onto the base ball. -/
theorem exists_regular_sheets (h : Hyperelliptic X) (x : X.val.carrier) (hx : h.ι x ≠ x) :
    letI := intrinsicFiniteMetric X.val
    ∃ r > 0,
      Disjoint (nativeBall X.val x r) (nativeBall X.val (h.ι x) r) ∧
      project h ⁻¹' ball (project h x) r =
        nativeBall X.val x r ∪ nativeBall X.val (h.ι x) r ∧
      (∃ e : nativeBall X.val x r ≃ᵢ ball (project h x) r,
        ∀ y, (e y).val = project h y.val) ∧
      (∃ e : nativeBall X.val (h.ι x) r ≃ᵢ ball (project h x) r,
        ∀ y, (e y).val = project h y.val) := by
  letI := intrinsicFiniteMetric X.val
  let r := dist x (h.ι x) / 4
  have hr : 0 < r := div_pos (dist_pos.mpr hx.symm) (by linarith)
  have hsep : 4 * r ≤ dist x (h.ι x) := by
    dsimp only [r]
    linarith
  have hsep' : 4 * r ≤ dist (h.ι x) (h.ι (h.ι x)) := by
    rw [h.ι_invol, dist_comm (h.ι x) x]
    exact hsep
  refine ⟨r, hr, disjoint_small_balls h x hr hsep, project_preimage_ball h x r,
    regular_ball_isometry h x r hsep, ?_⟩
  rw [← project_ι h x]
  exact regular_ball_isometry h (h.ι x) r hsep'

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegular

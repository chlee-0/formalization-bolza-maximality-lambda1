/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalReciprocalDisk
public import Bolza.R2EOctagonBelyiSide.SphereReciprocal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSphereCapInversion

open Set Metric Topology
open scoped ComplexConjugate
open Bolza.R2EOctagonBelyiSide.SphereReciprocal
open CutMeshPlanarNormalReciprocalDisk

abbrev includeComplex : ℂ → OnePoint ℂ := (↑)

private theorem complex_mem_image_iff {A : Set ℂ} {z : ℂ} :
    includeComplex z ∈ includeComplex '' A ↔ z ∈ A := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact OnePoint.coe_eq_coe.mp h ▸ hw
  · exact mem_image_of_mem includeComplex

private theorem mem_reciprocal_image_iff {A : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ reciprocal '' A ↔ reciprocal z ∈ A := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [reciprocal_involutive w]
    exact hw
  · intro h
    exact ⟨reciprocal z, h, reciprocal_involutive z⟩

/-- Invert a cap whose center is the pole. The result is the closed exterior
cap with reciprocal radius, including infinity. -/
theorem reciprocal_centered_cap (r : ℝ) (hr : 0 < r) :
    reciprocal '' (includeComplex '' closedBall 0 r) =
      (includeComplex '' ball 0 r⁻¹)ᶜ := by
  ext z
  rw [mem_reciprocal_image_iff]
  induction z using OnePoint.rec with
  | infty =>
    rw [reciprocal_infty, complex_mem_image_iff]
    constructor
    · intro _
      rintro ⟨w, _, hw⟩
      exact OnePoint.coe_ne_infty w hw
    · intro _
      exact mem_closedBall_self hr.le
  | coe w =>
    change reciprocal (includeComplex w) ∈ includeComplex '' closedBall 0 r ↔
      includeComplex w ∉ includeComplex '' ball 0 r⁻¹
    rw [complex_mem_image_iff]
    by_cases h : w = 0
    · subst w
      rw [reciprocal_zero]
      constructor
      · rintro ⟨x, _, hx⟩
        exact (OnePoint.coe_ne_infty x hx).elim
      · intro hn
        exact (hn (mem_ball_self (inv_pos.mpr hr))).elim
    · rw [reciprocal_coe h, complex_mem_image_iff, mem_closedBall_zero_iff,
        mem_ball_zero_iff, not_lt, norm_div, norm_one, one_div]
      exact inv_le_comm₀ (norm_pos_iff.mpr h) hr

/-- Invert a closed cap disjoint from the pole. Its image remains a finite
round cap with the completed-square center and radius. -/
theorem reciprocal_off_pole_cap {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : r < ‖a‖) :
    reciprocal '' (includeComplex '' closedBall a r) =
      includeComplex '' closedBall (conj a / (diskPower a r : ℂ)) (r / diskPower a r) := by
  ext z
  rw [mem_reciprocal_image_iff]
  induction z using OnePoint.rec with
  | infty =>
    rw [reciprocal_infty, complex_mem_image_iff]
    constructor
    · intro h
      exact (zero_notMem_disk_of_radius_lt_norm ha h).elim
    · rintro ⟨w, _, hw⟩
      exact (OnePoint.coe_ne_infty w hw).elim
  | coe w =>
    change reciprocal (includeComplex w) ∈ includeComplex '' closedBall a r ↔
      includeComplex w ∈ includeComplex '' closedBall (conj a / (diskPower a r : ℂ)) (r / diskPower a r)
    rw [complex_mem_image_iff]
    by_cases h : w = 0
    · subst w
      rw [reciprocal_zero]
      constructor
      · rintro ⟨x, _, hx⟩
        exact (OnePoint.coe_ne_infty x hx).elim
      · intro hz
        exact (zero_notMem_inverse_disk hr ha hz).elim
    · rw [reciprocal_coe h, complex_mem_image_iff]
      exact inverse_mem_closedBall_iff hr ha h

end Bolza.CutMeshPlanarNormalSphereCapInversion

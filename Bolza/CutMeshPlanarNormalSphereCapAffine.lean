/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSphereCapInversion
public import Bolza.R2EOctagonBelyiSide.SphereAffine
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSphereCapAffine

open Set Metric Topology
open Bolza.R2EOctagonBelyiSide.SphereAffine
open CutMeshPlanarNormalSphereCapInversion

theorem dist_affinePlane (a b : ℂ) (ha : a ≠ 0) (x y : ℂ) :
    dist (affinePlane a b ha x) (affinePlane a b ha y) = ‖a‖ * dist x y := by
  simp only [dist_eq_norm]
  change ‖(a * x + b) - (a * y + b)‖ = ‖a‖ * ‖x - y‖
  have he : (a * x + b) - (a * y + b) = a * (x - y) := by ring
  rw [he, norm_mul]

private theorem affinePlane_image_closedBall (a b c : ℂ) (ha : a ≠ 0) (r : ℝ) :
    affinePlane a b ha '' closedBall c r = closedBall (affinePlane a b ha c) (‖a‖ * r) := by
  let F := affinePlane a b ha
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hm (x : ℂ) : F x ∈ closedBall (F c) (‖a‖ * r) ↔ x ∈ closedBall c r := by
    simp only [mem_closedBall, F, dist_affinePlane]
    exact ⟨fun h => le_of_mul_le_mul_left h hp, fun h => mul_le_mul_of_nonneg_left h hp.le⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hm x).mpr hx
  · intro hy
    refine ⟨F.symm y, (hm _).mp ?_, F.apply_symm_apply y⟩
    rwa [F.apply_symm_apply]

private theorem affinePlane_image_ball (a b c : ℂ) (ha : a ≠ 0) (r : ℝ) :
    affinePlane a b ha '' ball c r = ball (affinePlane a b ha c) (‖a‖ * r) := by
  let F := affinePlane a b ha
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hm (x : ℂ) : F x ∈ ball (F c) (‖a‖ * r) ↔ x ∈ ball c r := by
    simp only [mem_ball, F, dist_affinePlane]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hp.le, fun h => mul_lt_mul_of_pos_left h hp⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hm x).mpr hx
  · intro hy
    refine ⟨F.symm y, (hm _).mp ?_, F.apply_symm_apply y⟩
    rwa [F.apply_symm_apply]

theorem affine_closedCap (a b c : ℂ) (ha : a ≠ 0) (r : ℝ) :
    affine a b ha '' (includeComplex '' closedBall c r) =
      includeComplex '' closedBall (a * c + b) (‖a‖ * r) := by
  rw [image_image]
  change (includeComplex ∘ affinePlane a b ha) '' closedBall c r = _
  rw [image_comp, affinePlane_image_closedBall] <;> rfl

theorem affine_exteriorCap (a b c : ℂ) (ha : a ≠ 0) (r : ℝ) :
    affine a b ha '' (includeComplex '' ball c r)ᶜ =
      (includeComplex '' ball (a * c + b) (‖a‖ * r))ᶜ := by
  rw [image_compl_eq (affine a b ha).bijective, image_image]
  change ((includeComplex ∘ affinePlane a b ha) '' ball c r)ᶜ = _
  rw [image_comp, affinePlane_image_ball] <;> rfl

end Bolza.CutMeshPlanarNormalSphereCapAffine

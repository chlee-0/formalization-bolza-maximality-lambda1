/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Carriers
public import Bolza.R2EOctagonBelyiSide.CayleyRotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutCoordinates

open Set Metric Model ClosedGeodesics ClosedGeodesicsAxis
open ThinPartUniformizingAction ThinPartCayleySchwarz
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold

local notation "IC" => 𝓘(ℂ)

/-- Changing both the point and its Cayley center by the same holomorphic
isometry changes the disk coordinate by a unit scalar. -/
theorem centered_cayley_covariance (f : ℍ ≃ᵢ ℍ) (hf : ContMDiff IC IC ω f) (z : ℍ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ w : ℍ, toDisk (f z) (f w) = u * toDisk z w := by
  have hn (w : ℂ) (hw : ‖w‖ < 1) : ‖normalized f z w‖ = ‖w‖ := by
    unfold normalized
    rw [toDisk_norm, f.dist_eq, ← toDisk_norm,
      R2EOctagonBelyiSide.CayleyRotation.toDisk_fromDisk z hw]
  have hz := normalized_zero f z
  let v : ℂ := 1 / 2
  have hv : ‖v‖ < 1 := by
    change ‖(1 : ℂ) / 2‖ < 1
    rw [norm_div, norm_one, Complex.norm_two]
    norm_num
  have hvne : v ≠ 0 := by norm_num [v]
  have hs : ‖dslope (normalized f z) 0 v‖ = (1 : ℝ) / 1 := by
    rw [dslope_of_ne _ hvne, slope_def_module, sub_zero, hz, sub_zero, norm_smul, norm_inv,
      hn v hv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne), div_one]
  have hmaps : MapsTo (normalized f z) (ball 0 1) (closedBall (normalized f z 0) 1) := by
    rw [hz]
    exact normalized_maps f z
  obtain ⟨u, hu, he⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    (normalized_differentiable f hf z) hmaps ⟨v, mem_ball_zero_iff.mpr hv, hs⟩
  refine ⟨u, by simpa only [div_one] using hu, fun w => ?_⟩
  have hw := he (mem_ball_zero_iff.mpr (toDisk_lt z w))
  change normalized f z (toDisk z w) = normalized f z 0 + (toDisk z w - 0) • u at hw
  rw [hz, sub_zero, zero_add, smul_eq_mul, normalized, fromDisk_toDisk] at hw
  exact hw.trans (mul_comm _ _)

/-- In the chosen axis coordinates the endpoint motion is the literal dilation. -/
theorem axis_coordinate_dilation {X : Surface} {g : X.group} (a : AxisData X g) (w : ℍ) :
    (((nativeSL2 a.matrix).symm ((g : ℍ ≃ᵢ ℍ) w)) : ℂ) =
      (Real.exp (translationLength X g) : ℂ) * ((nativeSL2 a.matrix).symm w : ℂ) := by
  let E := nativeSL2 a.matrix
  let L := translationLength X g
  letI : NeZero L := ⟨a.positive.ne'⟩
  have h : E⁻¹ * (g : ℍ ≃ᵢ ℍ) = nativeSL2 (periodMatrix L) * E⁻¹ := by
    calc
      _ = (E⁻¹ * (g : ℍ ≃ᵢ ℍ) * E) * E⁻¹ := by group
      _ = _ := congrArg (fun k => k * E⁻¹) a.conjugacy
  have hw := congrArg (fun e : ℍ ≃ᵢ ℍ => e w) h
  change E.symm ((g : ℍ ≃ᵢ ℍ) w) = nativeSL2 (periodMatrix L) (E.symm w) at hw
  change (E.symm ((g : ℍ ≃ᵢ ℍ) w) : ℂ) = (Real.exp L : ℂ) * (E.symm w : ℂ)
  rw [hw, periodMatrix_native]
  change (Real.exp (L * 1)) • (E.symm w : ℂ) = _
  rw [Complex.real_smul, mul_one]

end Bolza.PaperSkeleton.Straightening.CrosscutCoordinates

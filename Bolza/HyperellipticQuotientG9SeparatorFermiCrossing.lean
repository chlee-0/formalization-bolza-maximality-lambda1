/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorDiskStretch
public import Bolza.HyperellipticQuotientG9SeparatorSignedCayley
public import Bolza.HyperellipticQuotientG9SeparatorFermiNormals
public import Bolza.R2EOctagonBelyiSide.CayleyRotation
import Bolza.PaperSkeleton.Straightening.CrosscutCoordinates
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorFermiCrossing

open Set Topology Metric
open ThinPartCayleySchwarz ThinPartUniformizingAction
open R2EOctagonBelyiSide.CayleyRotation
open PaperSkeleton.Straightening.CrosscutCoordinates (centered_cayley_covariance)
open HyperellipticQuotientG9SeparatorDiskStretch HyperellipticQuotientG9SeparatorSignedCayley
open HyperellipticQuotientG9SeparatorFermiNormals
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

private theorem cayley_open (z : ℍ) :
    IsOpenEmbedding (fun w : ℍ => toDisk z w) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (toDisk_analytic z).continuous
    (toDisk_injective z) (fun U hU => (diskChart z).isOpen_image_of_subset_source hU (subset_univ _))

private def diskHomeomorph (z : ℍ) : ℍ ≃ₜ Disk where
  toFun w := ⟨toDisk z w, mem_ball_zero_iff.mpr (toDisk_lt z w)⟩
  invFun v := fromDisk z v.val
  left_inv := fromDisk_toDisk z
  right_inv v := Subtype.ext (toDisk_fromDisk z (mem_ball_zero_iff.mp v.property))
  continuous_toFun := (toDisk_analytic z).continuous.subtype_mk _
  continuous_invFun := (cayley_open z).isEmbedding.continuous_iff.mpr (by
    have he : (fun w : ℍ => toDisk z w) ∘ (fun v : Disk => fromDisk z v.val) = Subtype.val := by
      funext v
      exact toDisk_fromDisk z (mem_ball_zero_iff.mp v.property)
    rw [he]
    exact continuous_subtypeVal)

private def radialHomeomorph : ℝ ≃ₜ ℝ where
  toFun := Real.arsinh
  invFun := Real.sinh
  left_inv := Real.sinh_arsinh
  right_inv := Real.arsinh_sinh
  continuous_toFun := Real.continuous_arsinh
  continuous_invFun := Real.continuous_sinh

private theorem frame_multiplier (A : SL(2, ℝ)) (z : ℍ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ w : ℍ, toDisk z w = u * toDisk ((nativeSL2 A).symm z) ((nativeSL2 A).symm w) := by
  let E := nativeSL2 A
  have hE : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ A • w)
    exact UpperHalfPlane.contMDiff_smul (by simp)
  obtain ⟨u, hu, h⟩ := centered_cayley_covariance E hE (E.symm z)
  refine ⟨u, hu, fun w => ?_⟩
  change toDisk z w = u * toDisk (E.symm z) (E.symm w)
  simpa only [E.apply_symm_apply] using h (E.symm w)

private theorem signed_coordinate (A : SL(2, ℝ)) {z : ℍ}
    (hz : z ∈ nativeSL2 A '' vertical) {u : ℂ} (hu : ‖u‖ = 1)
    (hchart : ∀ w : ℍ, toDisk z w = u * toDisk ((nativeSL2 A).symm z) ((nativeSL2 A).symm w))
    (w : ℍ) :
    normal u (diskStretch (diskHomeomorph z w)) =
      Real.sinh (ThinPartFermi.radius ((nativeSL2 A).symm w)) := by
  let E := nativeSL2 A
  obtain ⟨p, hp, hpz⟩ := hz
  have hz₀ : (E.symm z).re = 0 := by
    rw [← hpz, E.symm_apply_apply]
    exact hp
  let d := toDisk (E.symm z) (E.symm w)
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hd : toDisk z w = u * d := hchart w
  have hnorm : Complex.normSq (u * d) = Complex.normSq d := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq u, hu, one_pow, one_mul]
  rw [diskStretch_apply]
  change normal u ((1 - Complex.normSq (toDisk z w))⁻¹ • toDisk z w) = _
  rw [normal_smul, hd, hnorm, normal, ← mul_assoc u⁻¹, inv_mul_cancel₀ hu₀, one_mul]
  rw [sinh_radius_toDisk (E.symm z) (E.symm w) hz₀]
  change (1 - Complex.normSq d)⁻¹ * (-2 * d.im) = -2 * d.im / (1 - Complex.normSq d)
  rw [div_eq_mul_inv, mul_comm]

private theorem image_axis_iff (A : SL(2, ℝ)) (w : ℍ) :
    w ∈ nativeSL2 A '' vertical ↔ ((nativeSL2 A).symm w).re = 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [(nativeSL2 A).symm_apply_apply]
    exact hp
  · intro h
    exact ⟨(nativeSL2 A).symm w, h, (nativeSL2 A).apply_symm_apply w⟩

private theorem sinh_radius_eq_zero (w : ℍ) :
    Real.sinh (ThinPartFermi.radius w) = 0 ↔ w.re = 0 := by
  rw [ThinPartFermi.radius, Real.sinh_arsinh, div_eq_zero_iff]
  simp only [w.im_ne_zero, or_false]

/-- The simultaneous signed Fermi radii of the two lifted bands are real
plane coordinates. Their closed radial inequalities cut out an actual
product rectangle, including the four marked sides. -/
theorem exists_fermi_crossing (A B : SL(2, ℝ)) {z : ℍ}
    (hA : z ∈ nativeSL2 A '' vertical) (hB : z ∈ nativeSL2 B '' vertical)
    (hne : nativeSL2 A '' vertical ≠ nativeSL2 B '' vertical) :
    ∃ E : ℍ ≃ₜ (ℝ × ℝ), ∀ w : ℍ,
      E w = (ThinPartFermi.radius ((nativeSL2 A).symm w),
        ThinPartFermi.radius ((nativeSL2 B).symm w)) := by
  obtain ⟨u, hu, huC⟩ := frame_multiplier A z
  obtain ⟨v, hv, hvC⟩ := frame_multiplier B z
  let K := fun w : ℍ => diskStretch (diskHomeomorph z w)
  have h₁ := signed_coordinate A hA hu huC
  have h₂ := signed_coordinate B hB hv hvC
  have hbad (h : ∀ w : ℍ, normal u (K w) = 0 ↔ normal v (K w) = 0) : False := by
    apply hne
    ext w
    rw [image_axis_iff A, image_axis_iff B,
      ← sinh_radius_eq_zero ((nativeSL2 A).symm w),
      ← sinh_radius_eq_zero ((nativeSL2 B).symm w), ← h₁ w, ← h₂ w]
    exact h w
  have uv : v ≠ u := fun h => hbad (fun w => by rw [h])
  have uv' : v ≠ -u := by
    intro h
    apply hbad
    intro w
    rw [h]
    have hh : normal (-u) (K w) = -normal u (K w) := by
      simp only [normal, inv_neg, neg_mul, Complex.neg_im]
      ring
    rw [hh, neg_eq_zero]
  obtain ⟨e, he⟩ := exists_normal_equiv u v hu hv uv uv'
  refine ⟨((diskHomeomorph z).trans diskStretch).trans
    (e.toHomeomorph.trans (radialHomeomorph.prodCongr radialHomeomorph)), fun w => ?_⟩
  change (Real.arsinh (e (K w)).1, Real.arsinh (e (K w)).2) = _
  rw [he]
  exact Prod.ext ((congrArg Real.arsinh (h₁ w)).trans (Real.arsinh_sinh _))
    ((congrArg Real.arsinh (h₂ w)).trans (Real.arsinh_sinh _))

end Bolza.HyperellipticQuotientG9SeparatorFermiCrossing

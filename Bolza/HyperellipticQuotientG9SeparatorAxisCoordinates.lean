/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutChords
public import Bolza.PaperSkeleton.Straightening.CrosscutAxisDisk
import all Bolza.PaperSkeleton.Straightening.CrosscutAxisDisk
import Bolza.R2EOctagonBelyiSide.CayleyRotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorAxisCoordinates

open Set Topology Bolza.PaperSkeleton
open Model ClosedGeodesics Straightening.Carriers Straightening.CrosscutAxisDisk
open Straightening.CrosscutChords Bolza.ThinPartCayleySchwarz
open Bolza.R2EOctagonBelyiSide.CayleyRotation
open scoped UpperHalfPlane

variable {X : Surface}

private theorem diameter_coordinate (z : ℍ) (e : (ℝ × ℝ) ≃L[ℝ] ℂ)
    (K : Set ℍ) (u : ℂ) (hu : ‖u‖ = 1)
    (hK : (fun w : ℍ => toDisk z w) '' K =
      (fun r : ℝ => u * (r : ℂ)) '' Ioo (-1 : ℝ) 1)
    (L : ℝ → ℝ × ℝ) (hL : ∀ r : ℝ, e (L r) = u * (r : ℂ)) (w : ℍ) :
    (∃ r : ℝ, e.symm (toDisk z w) = L r) ↔ w ∈ K := by
  constructor
  · rintro ⟨r, hr⟩
    have hw : toDisk z w = u * (r : ℂ) := by
      rw [← hL, ← hr, e.apply_symm_apply]
    have hn := toDisk_lt z w
    rw [hw, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    have hm : toDisk z w ∈ (fun w : ℍ => toDisk z w) '' K :=
      hK.symm ▸ ⟨r, abs_lt.mp hn, hw.symm⟩
    obtain ⟨v, hv, he⟩ := hm
    exact (toDisk_injective z he) ▸ hv
  · intro hw
    have hm := mem_image_of_mem (fun w : ℍ => toDisk z w) hw
    rw [hK] at hm
    obtain ⟨r, _, hr⟩ := hm
    have hr' : u * (r : ℂ) = toDisk z w := hr
    refine ⟨r, ?_⟩
    rw [← hr', ← hL r, e.symm_apply_apply]

/-- Centered real coordinates for two distinct axes meeting in the cover.
The two traces become the two coordinate axes. -/
theorem exists_axis_coordinates {g k : X.group} (hg : g ≠ 1) (hk : k ≠ 1)
    (hne : carrier g ≠ carrier k) {z : ℍ} (hzg : z ∈ carrier g) (hzk : z ∈ carrier k) :
    ∃ f : ℍ → ℝ × ℝ, IsOpenEmbedding f ∧ f z = (0, 0) ∧
      (∀ w, (f w).2 = 0 ↔ w ∈ carrier g) ∧
      (∀ w, (f w).1 = 0 ↔ w ∈ carrier k) := by
  obtain ⟨a⟩ := axisData_nonempty X g hg
  obtain ⟨b⟩ := axisData_nonempty X k hk
  obtain ⟨u, hu, hchart₁⟩ := normalized_chart_data a z
  obtain ⟨v, hv, hchart₂⟩ := normalized_chart_data b z
  have h₁ := diameter_of_chart a hzg u hchart₁
  have h₂ := diameter_of_chart b hzk v hchart₂
  have huv : v ≠ u := by
    intro h
    apply hne
    apply Set.image_injective.mpr (toDisk_injective z)
    rw [h₁, h₂, h]
  have huv' : v ≠ -u := by
    intro h
    apply hne
    apply Set.image_injective.mpr (toDisk_injective z)
    rw [h₁, h₂, h, neg_diameter]
  obtain ⟨e, he⟩ := exists_chord_equiv u v hu hv huv huv'
  let f := e.symm ∘ (fun w : ℍ => toDisk z w)
  have hOpen : IsOpenMap (fun w : ℍ => toDisk z w) := by
    intro U hU
    exact (diskChart z).isOpen_image_of_subset_source hU (Set.subset_univ _)
  have hEmb : IsOpenEmbedding f :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (e.symm.continuous.comp (toDisk_analytic z).continuous)
      (e.symm.injective.comp (toDisk_injective z))
      (e.symm.toHomeomorph.isOpenMap.comp hOpen)
  have hz₀ : toDisk z z = 0 := by simp [toDisk]
  refine ⟨f, hEmb, ?_, ?_, ?_⟩
  · change e.symm (toDisk z z) = (0, 0)
    rw [hz₀, map_zero]
    rfl
  · intro w
    have hL (r : ℝ) : e (r, 0) = u * (r : ℂ) := by
      rw [he]
      simp [Complex.real_smul, mul_comm]
    rw [← diameter_coordinate z e _ u hu h₁ (fun r => (r, 0)) hL w]
    exact ⟨fun h => ⟨_, Prod.ext rfl h⟩, fun ⟨_, h⟩ => congrArg Prod.snd h⟩
  · intro w
    have hL (r : ℝ) : e (0, -r) = v * (r : ℂ) := by
      rw [he]
      simp [Complex.real_smul, mul_comm]
    rw [← diameter_coordinate z e _ v hv h₂ (fun r => (0, -r)) hL w]
    constructor
    · intro h
      refine ⟨-(f w).2, ?_⟩
      change f w = (0, -(-(f w).2))
      exact Prod.ext h (neg_neg ((f w).2)).symm
    · rintro ⟨r, h⟩
      exact congrArg Prod.fst h

end Bolza.HyperellipticQuotientG9SeparatorAxisCoordinates

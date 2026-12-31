/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletPairing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySynchronizedMarks

open Set Model ThinPartBisectorMeasure
open scoped UpperHalfPlane

variable {X : Surface}

/-- Add the marks transported from the paired Dirichlet side. -/
def pairedMarks (S : X.group → Set ℍ) (g : X.group) : Set ℍ :=
  S g ∪ (g : ℍ ≃ᵢ ℍ) '' S g⁻¹

private theorem inverse_pairing_symm (g : X.group) :
    ((g⁻¹ : X.group) : ℍ ≃ᵢ ℍ).symm = (g : ℍ ≃ᵢ ℍ) := by
  change (g : ℍ ≃ᵢ ℍ).symm.symm = (g : ℍ ≃ᵢ ℍ)
  exact IsometryEquiv.symm_symm _

theorem pairedMarks_pair (S : X.group → Set ℍ) (g : X.group) :
    (g : ℍ ≃ᵢ ℍ).symm '' pairedMarks S g = pairedMarks S g⁻¹ := by
  let e : ℍ ≃ᵢ ℍ := g
  change e.symm '' (S g ∪ e '' S g⁻¹) = S g⁻¹ ∪ e.symm '' S (g⁻¹)⁻¹
  rw [image_union, image_image, inv_inv]
  have he : (fun z : ℍ => e.symm (e z)) = id := funext e.symm_apply_apply
  rw [he, image_id, union_comm]

theorem pairedMarks_finite (S : X.group → Set ℍ) (hS : ∀ g, (S g).Finite) (g : X.group) :
    (pairedMarks S g).Finite :=
  (hS g).union ((hS g⁻¹).image _)

theorem pairedMarks_subset (x : ℍ) (S : X.group → Set ℍ)
    (hS : ∀ g, S g ⊆ cellOverlap X.group x g) (g : X.group) :
    pairedMarks S g ⊆ cellOverlap X.group x g := by
  apply union_subset (hS g)
  have hp : (g : ℍ ≃ᵢ ℍ) '' cellOverlap X.group x g⁻¹ = cellOverlap X.group x g := by
    simpa only [inverse_pairing_symm, inv_inv] using cellOverlap_paired X.group x g⁻¹
  exact (image_mono (hS g⁻¹)).trans hp.subset

/-- Consecutive distinct marks have no third mark on their geodesic segment. -/
def Consecutive (M : Set ℍ) (u v : ℍ) : Prop :=
  u ∈ M ∧ v ∈ M ∧ u ≠ v ∧
    ∀ z ∈ M, dist u z + dist z v = dist u v → z = u ∨ z = v

private theorem consecutive_image (e : ℍ ≃ᵢ ℍ) {M : Set ℍ} {u v : ℍ}
    (h : Consecutive M u v) : Consecutive (e '' M) (e u) (e v) := by
  refine ⟨mem_image_of_mem e h.1, mem_image_of_mem e h.2.1,
    e.injective.ne h.2.2.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ he
  simp only [e.dist_eq] at he
  rcases h.2.2.2 z hz he with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The paired marks have the same consecutive pairs under the side pairing. -/
theorem pairedMarks_consecutive_iff (S : X.group → Set ℍ) (g : X.group) (u v : ℍ) :
    Consecutive (pairedMarks S g) u v ↔
      Consecutive (pairedMarks S g⁻¹) ((g : ℍ ≃ᵢ ℍ).symm u) ((g : ℍ ≃ᵢ ℍ).symm v) := by
  let e : ℍ ≃ᵢ ℍ := g
  constructor
  · intro h
    exact pairedMarks_pair S g ▸ consecutive_image e.symm h
  · intro h
    have hp : e '' pairedMarks S g⁻¹ = pairedMarks S g := by
      simpa only [inverse_pairing_symm, inv_inv] using pairedMarks_pair S g⁻¹
    have hh := consecutive_image e h
    change Consecutive (e '' pairedMarks S g⁻¹) (e (e.symm u)) (e (e.symm v)) at hh
    simpa only [hp, e.apply_symm_apply] using hh

end Bolza.PaperSkeleton.BersDraft.CutTopologySynchronizedMarks

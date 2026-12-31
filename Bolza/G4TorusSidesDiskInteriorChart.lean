/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesRoundChart
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDiskInteriorChart

open Set Metric Topology TauCeti PaperSkeleton.Model
open ThinPartFermi (Plane)
open G4TorusSidesCrosscutRim

private def intoRegion {Y : Type*} [TopologicalSpace Y] {A W : Set Y}
    (h : W ⊆ interior A) (w : W) : A :=
  ⟨w.val, interior_subset (h w.property)⟩

private theorem intoRegion_openEmbedding {Y : Type*} [TopologicalSpace Y] {A W : Set Y}
    (h : W ⊆ interior A) (hW : IsOpen W) : IsOpenEmbedding (intoRegion h) := by
  have hi : IsEmbedding (intoRegion h) :=
    (IsEmbedding.subtypeVal.of_comp_iff).mp (show IsEmbedding
      ((Subtype.val : A → Y) ∘ intoRegion h) from IsEmbedding.subtypeVal)
  have hr : range (intoRegion h) = (Subtype.val : A → Y) ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact w.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  exact ⟨hi, hr.symm ▸ hW.preimage continuous_subtypeVal⟩

private theorem openEmbedding_disk_coe {Y : Type*} [TopologicalSpace Y] {g : Y → Disk}
    (hg : IsOpenEmbedding g) (hball : ∀ x, (g x).val ∈ ball (0 : ℂ) 1) :
    IsOpenEmbedding ((Subtype.val : Disk → ℂ) ∘ g) := by
  have hR := hg.isOpen_range
  change IsOpen[TopologicalSpace.induced (Subtype.val : Disk → ℂ) inferInstance] (range g) at hR
  obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp hR
  have hImage : range ((Subtype.val : Disk → ℂ) ∘ g) = ball (0 : ℂ) 1 ∩ V := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      have hmem : g w ∈ (Subtype.val : Disk → ℂ) ⁻¹' V := hEq.symm ▸ mem_range_self w
      exact ⟨hball w, hmem⟩
    · rintro ⟨hz, hzV⟩
      let v : Disk := ⟨z, ball_subset_closedBall hz⟩
      have hv : v ∈ range g := hEq ▸ (show v ∈ (Subtype.val : Disk → ℂ) ⁻¹' V from hzV)
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, congrArg Subtype.val hw⟩
  exact ⟨IsEmbedding.subtypeVal.comp hg.isEmbedding, hImage.symm ▸ isOpen_ball.inter hV⟩

private theorem maps_interior {X : Surface} {A : Set X.carrier} (E : Disk ≃ₜ A)
    (z : A) (hz : z.val ∈ interior A) : (E.symm z).val ∈ ball (0 : ℂ) 1 := by
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  have hi := E.symm.coe_apply_mem_interior_iff (E := Plane) (F := ℂ) hdim z
  rw [interior_closedBall (0 : ℂ) one_ne_zero] at hi
  exact hi.mpr hz

private theorem rim_fixed_preserves_ball (J : Disk ≃ₜ Disk) (hJ : ∀ z : Disk, z.val ∈ Rim → J z = z)
    (z : Disk) (hz : z.val ∈ ball (0 : ℂ) 1) : (J z).val ∈ ball (0 : ℂ) 1 := by
  by_contra hn
  have hrim : (J z).val ∈ Rim := mem_sphere_zero_iff_norm.mpr
    (le_antisymm (mem_closedBall_zero_iff.mp (J z).property)
      (le_of_not_gt (fun h => hn (mem_ball_zero_iff.mpr h))))
  have he : J z = z := J.injective (hJ (J z) hrim)
  exact hn (he.symm ▸ hz)

def interiorCoordinate {X : Surface} {A W : Set X.carrier} (E : Disk ≃ₜ A)
    (h : W ⊆ interior A) (J : Disk ≃ₜ Disk) (z : W) : ℂ :=
  (J (E.symm ⟨z.val, interior_subset (h z.property)⟩)).val

theorem interiorCoordinate_ball {X : Surface} {A W : Set X.carrier} (E : Disk ≃ₜ A)
    (h : W ⊆ interior A) (J : Disk ≃ₜ Disk) (hJ : ∀ z : Disk, z.val ∈ Rim → J z = z)
    (z : W) : interiorCoordinate E h J z ∈ ball (0 : ℂ) 1 :=
  rim_fixed_preserves_ball J hJ _ (maps_interior E _ (h z.property))

/-- A disk homeomorphism fixing its rim gives honest open coordinates
on an open subset of the actual disk interior. -/
theorem interiorCoordinate_openEmbedding {X : Surface} {A W : Set X.carrier}
    (E : Disk ≃ₜ A) (h : W ⊆ interior A) (hW : IsOpen W)
    (J : Disk ≃ₜ Disk) (hJ : ∀ z : Disk, z.val ∈ Rim → J z = z) :
    IsOpenEmbedding (interiorCoordinate E h J) :=
  openEmbedding_disk_coe
    (J.isOpenEmbedding.comp (E.symm.isOpenEmbedding.comp (intoRegion_openEmbedding h hW)))
    (interiorCoordinate_ball E h J hJ)

end Bolza.G4TorusSidesDiskInteriorChart

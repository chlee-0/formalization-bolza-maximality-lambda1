/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesDiskInterpolation
public import Bolza.G4TorusSidesSupport
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSupportedHomotopy

open Set Metric Topology PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsHomotopy
open G4TorusSidesCrosscutRim G4TorusSidesDiskInterpolation G4TorusSidesSupport

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

section Construction

variable (E : Disk ≃ₜ A) (H : Y ≃ₜ Y) (hfix : ∀ z ∉ A, H z = z)

private def supportedCoordinate (z : A) : Disk := E.symm ⟨H z.val, maps_region H hfix z.property⟩

private theorem supportedCoordinate_continuous : Continuous (supportedCoordinate E H hfix) :=
  E.symm.continuous.comp ((H.continuous.comp continuous_subtypeVal).subtype_mk _)

private def diskMotion (w : unitInterval × A) : Y :=
  (E (diskMix w.1 (E.symm w.2) (supportedCoordinate E H hfix w.2))).val

private theorem diskMotion_continuous : Continuous (diskMotion E H hfix) :=
  continuous_subtypeVal.comp (E.continuous.comp (diskMix_continuous.comp
    (continuous_fst.prodMk ((E.symm.continuous.comp continuous_snd).prodMk
      ((supportedCoordinate_continuous E H hfix).comp continuous_snd)))))

private def motion (w : unitInterval × Y) : Y := by
  classical
  exact if hw : w.2 ∈ A then diskMotion E H hfix (w.1, ⟨w.2, hw⟩) else w.2

private theorem motion_mem (w : unitInterval × Y) (hw : w.2 ∈ A) :
    motion E H hfix w = diskMotion E H hfix (w.1, ⟨w.2, hw⟩) := by
  unfold motion
  rw [dif_pos hw]

private theorem motion_notMem (w : unitInterval × Y) (hw : w.2 ∉ A) :
    motion E H hfix w = w.2 := by
  unfold motion
  rw [dif_neg hw]

private theorem motion_fixed (w : unitInterval × Y) (hw : H w.2 = w.2) :
    motion E H hfix w = w.2 := by
  by_cases hz : w.2 ∈ A
  · rw [motion_mem E H hfix w hz]
    let z : A := ⟨w.2, hz⟩
    change (E (diskMix w.1 (E.symm z) (supportedCoordinate E H hfix z))).val = w.2
    have he : (⟨H z.val, maps_region H hfix z.property⟩ : A) = z := Subtype.ext hw
    rw [show supportedCoordinate E H hfix z = E.symm z from congrArg E.symm he,
      diskMix_self, E.apply_symm_apply]
  · exact motion_notMem E H hfix w hz

private theorem motion_continuous [T2Space Y] (hA : IsClosed A) :
    Continuous (motion E H hfix) := by
  let C := (Prod.snd : unitInterval × Y → Y) ⁻¹' A
  let D := (Prod.snd : unitInterval × Y → Y) ⁻¹' closure Aᶜ
  have hC : ContinuousOn (motion E H hfix) C := by
    apply continuousOn_iff_continuous_restrict.mpr
    let i : C → unitInterval × A := fun z => (z.val.1, ⟨z.val.2, z.property⟩)
    have hi : Continuous i := (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    exact ((diskMotion_continuous E H hfix).comp hi).congr
      (fun z => (motion_mem E H hfix z.val z.property).symm)
  have hD : ContinuousOn (motion E H hfix) D :=
    continuous_snd.continuousOn.congr (fun z hz =>
      motion_fixed E H hfix z (fixes_exterior_closure H hfix hz))
  have hU : C ∪ D = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z.2 ∈ A
    · exact Or.inl hz
    · exact Or.inr (subset_closure (show z.2 ∈ Aᶜ from hz))
  have h := hC.union_of_isClosed hD (hA.preimage continuous_snd)
    (isClosed_closure.preimage continuous_snd)
  rw [hU] at h
  exact continuousOn_univ.mp h

end Construction

/-- Interpolate a homeomorphism supported in a closed coordinate disk
to the identity by a homotopy fixed outside that disk. -/
theorem exists_disk_supported_homotopy [T2Space Y]
    (E : Disk ≃ₜ A) (H : Y ≃ₜ Y) (hfix : ∀ z ∉ A, H z = z) :
    ∃ G : C(unitInterval × Y, Y), (∀ z, G (0, z) = z) ∧
      (∀ z, G (1, z) = H z) ∧ ∀ s : unitInterval, ∀ z ∉ A, G (s, z) = z := by
  letI compactDisk : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hA : IsClosed A := by
    have he : range ((Subtype.val : A → Y) ∘ E) = A := by
      rw [E.surjective.range_comp, Subtype.range_val]
    rw [← he]
    exact (isCompact_range (continuous_subtypeVal.comp E.continuous)).isClosed
  refine ⟨⟨motion E H hfix, motion_continuous E H hfix hA⟩, ?_, ?_, ?_⟩
  · intro z
    change motion E H hfix (0, z) = z
    by_cases hz : z ∈ A
    · rw [show motion E H hfix (0, z) = diskMotion E H hfix (0, ⟨z, hz⟩) from
        motion_mem E H hfix (0, z) hz]
      change (E (diskMix 0 (E.symm ⟨z, hz⟩) (supportedCoordinate E H hfix ⟨z, hz⟩))).val = z
      rw [diskMix_zero, E.apply_symm_apply]
    · exact motion_notMem E H hfix (0, z) hz
  · intro z
    change motion E H hfix (1, z) = H z
    by_cases hz : z ∈ A
    · rw [show motion E H hfix (1, z) = diskMotion E H hfix (1, ⟨z, hz⟩) from
        motion_mem E H hfix (1, z) hz]
      change (E (diskMix 1 (E.symm ⟨z, hz⟩) (supportedCoordinate E H hfix ⟨z, hz⟩))).val = H z
      rw [diskMix_one]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨H z, maps_region H hfix hz⟩)
    · exact (motion_notMem E H hfix (1, z) hz).trans (hfix z hz).symm
  · exact fun s z hz => motion_notMem E H hfix (s, z) hz

/-- Disk-supported crosscut moves preserve the free class of any loop,
also when the loop's chosen basepoint lies in the disk. -/
theorem freeHomotopic_of_disk_support {X : Surface} {A' : Set X.carrier}
    (D : Disk ≃ₜ A') (F : X.carrier ≃ₜ X.carrier) (hF : ∀ z ∉ A', F z = z)
    {x : X.carrier} (p : Path x x) : FreeHomotopic X p (p.map F.continuous) := by
  obtain ⟨G, h₀, h₁, _⟩ := exists_disk_supported_homotopy D F hF
  exact ⟨{
    toFun := fun w => G (w.1, p w.2)
    continuous_toFun := G.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
    map_zero_left := fun t => h₀ (p t)
    map_one_left := fun t => h₁ (p t)
    prop' := fun s => congrArg (fun z => G (s, z)) (p.target.trans p.source.symm)
  }⟩

end Bolza.G4TorusSidesSupportedHomotopy

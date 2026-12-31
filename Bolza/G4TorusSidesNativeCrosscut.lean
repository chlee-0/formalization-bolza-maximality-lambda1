/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutGlue
public import Bolza.G4TorusSidesDiskChord
public import Bolza.PaperSkeleton.Model
import Bolza.ThetaFamily.Dumbbell.DistortionClosedBandExtension
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNativeCrosscut

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim G4TorusSidesCrosscutGlue G4TorusSidesDiskChord
open ThinPartFermi (Plane)
open ThetaFamily.Dumbbell.DistortionClosedBandExtension

private theorem disk_subset_closed {X : Surface} {A : Set X.carrier} (E : Disk ≃ₜ A) : IsClosed A := by
  letI compactDisk : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have h : range ((Subtype.val : A → X.carrier) ∘ E) = A := by
    rw [E.surjective.range_comp, Subtype.range_val]
  rw [← h]
  exact (isCompact_range (continuous_subtypeVal.comp E.continuous)).isClosed

private theorem frontier_maps_to_rim {X : Surface} {A : Set X.carrier} (E : Disk ≃ₜ A)
    (z : A) (hz : z.val ∈ frontier A) : (E.symm z).val ∈ Rim := by
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  have hi := E.symm.coe_apply_mem_interior_iff (E := Plane) (F := ℂ) hdim z
  rw [interior_closedBall (0 : ℂ) one_ne_zero] at hi
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (E.symm z).property)
    (le_of_not_gt (fun h => hz.2 (hi.mp (mem_ball.mpr h)))))

/-- Replace a crosscut in a closed disk of the actual surface by another
crosscut with the same endpoints. Keep the given parameter and fix the
complement of the disk. -/
theorem exists_supported_crosscut_replacement {X : Surface} {A : Set X.carrier}
    (E : Disk ≃ₜ A) {x y : ℂ} (p q : Path x y)
    (hp : p.IsCrosscut (ball (0 : ℂ) 1)) (hq : q.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ F : X.carrier ≃ₜ X.carrier,
      (∀ t : unitInterval,
        F (E ⟨p t, cut_subset_disk hp (mem_range_self t)⟩).val =
          (E ⟨q t, cut_subset_disk hq (mem_range_self t)⟩).val) ∧ ∀ z ∉ A, F z = z := by
  obtain ⟨J, hJ, hfix⟩ := exists_disk_crosscut_replacement p q hp hq
  let C := E.symm.trans (J.trans E)
  have hC (z : A) (hz : z.val ∈ frontier A) : C z = z := by
    change E (J (E.symm z)) = z
    rw [hfix _ (frontier_maps_to_rim E z hz), E.apply_symm_apply]
  let hA := disk_subset_closed E
  let F := extendByIdentity hA C hC
  refine ⟨F, ?_, fun z hz => extendByIdentity_notMem hA C hC hz⟩
  intro t
  let u : Disk := ⟨p t, cut_subset_disk hp (mem_range_self t)⟩
  let v : Disk := ⟨q t, cut_subset_disk hq (mem_range_self t)⟩
  have huv : J u = v := Subtype.ext (hJ t)
  change extendByIdentity hA C hC (E u).val = _
  rw [extendByIdentity_mem hA C hC (E u).property]
  change (E (J (E.symm (E u)))).val = (E v).val
  rw [E.symm_apply_apply, huv]

/-- Straighten a single disk crosscut to its chord by an ambient
homeomorphism with support in the disk. -/
theorem exists_supported_chord_straightening {X : Surface} {A : Set X.carrier}
    (E : Disk ≃ₜ A) {x y : ℂ} (p : Path x y) (hp : p.IsCrosscut (ball (0 : ℂ) 1)) :
    ∃ F : X.carrier ≃ₜ X.carrier,
      (∀ (t : unitInterval) (ht : (Path.segment x y) t ∈ Disk),
        F (E ⟨p t, cut_subset_disk hp (mem_range_self t)⟩).val =
          (E ⟨(Path.segment x y) t, ht⟩).val) ∧ ∀ z ∉ A, F z = z := by
  obtain ⟨hi, hx, hy, _⟩ := Path.isCrosscut_def.mp hp
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hx hy
  have hne : x ≠ y := by
    intro he
    exact zero_ne_one (hi (p.source.trans (he.trans p.target.symm)))
  obtain ⟨F, hF, hf⟩ := exists_supported_crosscut_replacement E p (Path.segment x y) hp
    (segment_is_crosscut hx hy hne)
  exact ⟨F, fun t _ => hF t, hf⟩

end Bolza.G4TorusSidesNativeCrosscut

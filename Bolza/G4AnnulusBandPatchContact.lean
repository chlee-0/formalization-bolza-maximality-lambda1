/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberCappedRange
public import Bolza.CutMeshPlanarNormalFiniteDiskAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusBandPatchContact

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalChamberCappedRange
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalFiniteDiskAssembly

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)

/-- A value of the band projection in a closed chamber lies on its
frontier. This also covers the contact with the back disk. -/
theorem band_image_on_chamber_frontier (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (x : BandAttachment F) {z : ℂ}
    (hz : z ∈ closure (strictChamber p q r s))
    (hx : attachedBandMap F hR x = includeComplex z) :
    z ∈ frontier (closure (strictChamber p q r s)) := by
  refine ⟨subset_closure hz, ?_⟩
  intro hi
  have hu := chamber_interior_subset_unbanded hpq s hi
  have hmem : includeComplex z ∈ range (attachedBandMap F hR) := ⟨x, hx⟩
  rw [attachedBand_range, roundSphereBack_range] at hmem
  rcases hmem with hback | ⟨v, hv, he⟩
  · exact hback ⟨z, hu.1, rfl⟩
  · exact hu.2 (OnePoint.coe_eq_coe.mp he ▸ hv)

variable {J : Type} {X : J → Type} [∀ j, TopologicalSpace (X j)]
variable {D : BandAttachment F ≃ₜ Disk} {C : ∀ j, X j ≃ₜ Disk}

/-- A patch point whose image agrees with a band value has an outer
representative on the band disk. Its attaching parameter gives the
representative even when the band value has a second middle copy. -/
theorem patch_rep_of_band_image (hpq : ∀ i, p i ≠ q i)
    (A : DiskAttachingFamily D C) (s : J → ι → Bool) (G : ∀ j, X j → ℂ)
    (hG : ∀ j y, G j y ∈ closure (strictChamber p q r (s j)))
    (houter : ∀ j y, G j y ∈ frontier (closure (strictChamber p q r (s j))) →
      y ∈ range (A.patchArc j))
    (hattach : ∀ j t, attachedBandMap F hR (A.baseArc j t) = includeComplex (G j (A.patchArc j t)))
    (x : BandAttachment F) (j : J) (y : X j)
    (h : attachedBandMap F hR x = includeComplex (G j y)) :
    ∃ t, familyPatchPoint A j y = familyBasePoint A (A.baseArc j t) ∧
      attachedBandMap F hR x = attachedBandMap F hR (A.baseArc j t) := by
  obtain ⟨t, ht⟩ := houter j y
    (band_image_on_chamber_frontier F hR hpq (s j) x (hG j y) h)
  subst y
  have hglue : familyBasePoint A (A.baseArc j t) = familyPatchPoint A j (A.patchArc j t) :=
    Quot.sound ⟨(j, t), rfl, rfl⟩
  exact ⟨t, hglue.symm, h.trans (hattach j t).symm⟩

end Bolza.G4AnnulusBandPatchContact

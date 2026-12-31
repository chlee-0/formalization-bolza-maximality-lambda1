/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalNormalizedChamberDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorPaste

open Set Metric Topology
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSphereCapInversion
open CutMeshEqualityPantsCircleInterval

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Paste using the actual attachment relation. The projection field
of the original chart supplies the equality at every attaching parameter. -/
theorem exists_normalizedSectorPaste (N : NormalizedChamberDisk A g hm)
    (f : ∀ j : ChamberSector orders, NormalizedSectorSource (capped j.1) (g j) → ℂ)
    (hc : ∀ j, Continuous (f j))
    (ho : ∀ j u, f j (normalizedSectorOuter (g j) (hm j) (capped j.1) u) =
      ((orders j.1).chart (circlePoint (A.angleChart j u).val)).val) :
    ∃ P : N.Source → OnePoint ℂ, Continuous P ∧
      (∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x) ∧
      (∀ j x, P (familyPatchPoint N.attach j x) = includeComplex (f j x)) ∧
      range P = range (attachedBandMap F hR) ∪ (⋃ j, includeComplex '' range (f j)) := by
  let pmap (v : Σ j : ChamberSector orders, NormalizedSectorSource (capped j.1) (g j)) :
      OnePoint ℂ := includeComplex (f v.1 v.2)
  let P : N.Source → OnePoint ℂ :=
    Quot.lift (Sum.elim (attachedBandMap F hR) pmap) (by
      rintro _ _ ⟨⟨j, u⟩, rfl, rfl⟩
      change attachedBandMap F hR (N.attach.baseArc j u) =
        includeComplex (f j (N.attach.patchArc j u))
      rw [N.baseArc_eq, N.patchArc_eq, ho]
      exact A.projection j u)
  have hp : Continuous pmap := continuous_sigma_iff.mpr fun j =>
    OnePoint.isOpenEmbedding_coe.continuous.comp (hc j)
  refine ⟨P, continuous_quot_lift _ ((attachedBandMap_continuous F hR).sumElim hp),
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := Quot.exists_rep x
    rcases v with y | ⟨j, y⟩
    · exact Or.inl (mem_range_self y)
    · exact Or.inr (mem_iUnion.mpr ⟨j, f j y, mem_range_self y, rfl⟩)
  · rintro (⟨x, rfl⟩ | hz)
    · exact ⟨familyBasePoint N.attach x, rfl⟩
    · obtain ⟨j, _, ⟨x, rfl⟩, rfl⟩ := mem_iUnion.mp hz
      exact ⟨familyPatchPoint N.attach j x, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorPaste

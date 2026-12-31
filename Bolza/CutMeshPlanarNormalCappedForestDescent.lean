/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CutMeshPlanarNormalRim
import Bolza.CutMeshPlanarNormalPlaneInSphere

noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCappedForestDescent

open Set Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open CutMeshPlanarNormalRim (MarkedDisk)

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}
variable {R : CellRealization K M} {removed : Finset (Fin e)}

/-- A pasted sphere map with the exact forest fibres descends to an
embedding of the actual forest sewing and retains its entire range. -/
theorem exists_capped_forest_embedding (hd : MarkedDisk R removed)
    (F : TreeCut R removed → OnePoint Plane) (hF : Continuous F)
    (hfibre : ∀ x y, F x = F y ↔
      Quot.mk (forestIdentification R removed) x = Quot.mk (forestIdentification R removed) y) :
    ∃ E : ForestZip R removed → OnePoint Plane,
      IsEmbedding E ∧ (∀ x, E (Quot.mk (forestIdentification R removed) x) = F x) ∧ range E = range F := by
  obtain ⟨C, _⟩ := hd
  letI cutCompact : CompactSpace (TreeCut R removed) := C.symm.compactSpace
  let q : TreeCut R removed → ForestZip R removed := Quot.mk (forestIdentification R removed)
  have hq : Function.Surjective q := fun z => Quot.exists_rep z
  letI zipCompact : CompactSpace (ForestZip R removed) :=
    Function.Surjective.compactSpace continuous_quot_mk hq
  have hrespect (x y : TreeCut R removed) (hxy : forestIdentification R removed x y) :
      F x = F y := (hfibre x y).mpr (Quot.sound hxy)
  let E : ForestZip R removed → OnePoint Plane := Quot.lift F hrespect
  have hE : Continuous E := continuous_quot_lift _ hF
  have hinj : Function.Injective E := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := hq x
    obtain ⟨v, rfl⟩ := hq y
    exact (hfibre u v).mp hxy
  refine ⟨E, (hE.isClosedEmbedding hinj).isEmbedding, fun _ => rfl, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨q x, rfl⟩

end Bolza.CutMeshPlanarNormalCappedForestDescent

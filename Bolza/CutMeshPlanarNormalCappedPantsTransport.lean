/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CutMeshPlanarNormalCappedForestDescent
import Bolza.CutMeshPlanarNormalCapsToBanks
import Bolza.CutMeshPlanarNormalComparison

noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCappedPantsTransport

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs
open PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison (modelCuff)
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutTopologyTruncation
open CutMeshPlanarNormalPlaneInSphere (includePlane)
open CutMeshPlanarNormalRim (MarkedDisk)
open CutMeshPlanarNormalCapsToBanks (exists_banks_from_convex_caps)
open CutMeshPlanarNormalCappedForestDescent (exists_capped_forest_embedding)
open CutMeshPlanarNormalComparison (exists_actual_comparison_of_banks)

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- The unchanged retained cuff slots before the last forest sewing. -/
def cutCuffSlots (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (i : Fin (C.boundaryCount k)) : Set (TreeCut T.cells removed) :=
  {x | ∃ (j : Fin ((T.mesh.cycle i).length + 1)) (p : Fin T.f × Fin 3) (t : EdgeDomain),
    T.mesh.faceEdge p.1 p.2 = (T.mesh.cycle i).edge j ∧ cutSide T.cells removed p t = x}

private theorem cutCuffSlots_image (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (i : Fin (C.boundaryCount k)) :
    Quot.mk (forestIdentification T.cells removed) '' cutCuffSlots T removed i =
      zippedCuff T removed i := by
  ext z
  constructor
  · rintro ⟨_, ⟨j, p, t, hp, rfl⟩, rfl⟩
    exact ⟨j, p, t, hp, rfl⟩
  · rintro ⟨j, p, t, hp, rfl⟩
    exact ⟨cutSide T.cells removed p t, ⟨j, p, t, hp, rfl⟩, rfl⟩

/-- Transport the three actual convex caps to the model and retain their
cuff labels. The pasted map is specified on the original tree cut. -/
theorem actual_pants_of_capped_tree_cut (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hd : MarkedDisk T.cells removed) (label : Fin (C.boundaryCount k) ≃ Fin 3)
    (F : TreeCut T.cells removed → OnePoint Plane) (hF : Continuous F)
    (hfibre : ∀ x y, F x = F y ↔ Quot.mk (forestIdentification T.cells removed) x =
      Quot.mk (forestIdentification T.cells removed) y)
    (cap : Fin 3 → Set Plane) (hdis : Pairwise (fun i j => Disjoint (cap i) (cap j)))
    (hcap : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty)
    (hrange : range F = (⋃ i, includePlane '' interior (cap i))ᶜ)
    (hcuff : ∀ i, F '' cutCuffSlots T removed i = includePlane '' frontier (cap (label i))) :
    (∃ E : C.piece k ≃ₜ pantsRegion,
      ∀ i, E '' ((Subtype.val : C.piece k → X.carrier) ⁻¹' boundary A (T.cuffLabel i).val) =
        modelCuff (label i)) ∧ Nonempty (C.interior k ≃ₜ interior pantsRegion) := by
  obtain ⟨E, hE, he, hr⟩ := exists_capped_forest_embedding hd F hF hfibre
  have hc (i : Fin (C.boundaryCount k)) :
      E '' zippedCuff T removed i = includePlane '' frontier (cap (label i)) := by
    rw [← cutCuffSlots_image, image_image]
    exact (congrArg (fun g : TreeCut T.cells removed → OnePoint Plane =>
      g '' cutCuffSlots T removed i) (funext he)).trans (hcuff i)
  obtain ⟨left, right, hl, hright, hcover, hcross, hcuffs⟩ :=
    exists_banks_from_convex_caps E hE cap hdis hcap (hr.trans hrange) label (zippedCuff T removed) hc
  exact exists_actual_comparison_of_banks T D label left right hl hright hcover hcross hcuffs

end Bolza.CutMeshPlanarNormalCappedPantsTransport

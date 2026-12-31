/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestModel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalComparison

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.Theta (pantsRegion)
open HyperbolicPants.PlanarPants
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsZip PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs
open PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison PaperSkeleton.BersDraft.CutMeshEqualityPantsForestModel
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- Assemble the compact comparison on the actual piece and retain the
interior comparison and all three signed cuff labels. -/
theorem exists_actual_comparison_of_banks (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (label : Fin (C.boundaryCount k) ≃ Fin 3)
    (left right : upper → ForestZip T.cells removed)
    (hleft : IsClosedEmbedding left) (hright : IsClosedEmbedding right)
    (hcover : range left ∪ range right = univ)
    (hcross : ∀ p q, left p = right q ↔ p = q ∧ p.val.2 = 0)
    (hcuff : ∀ i, zippedCuff T removed i =
      left '' (upperIn ⁻¹' modelCuff (label i)) ∪ right '' (lowerIn ⁻¹' modelCuff (label i))) :
    (∃ E : C.piece k ≃ₜ pantsRegion,
      ∀ i, E '' ((Subtype.val : C.piece k → X.carrier) ⁻¹' boundary A (T.cuffLabel i).val) =
        modelCuff (label i)) ∧ Nonempty (C.interior k ≃ₜ interior pantsRegion) := by
  obtain ⟨F, hF⟩ := exists_forest_cuff_homeomorph T D
  obtain ⟨G, _, _, hG⟩ := exists_planar_comparison left right hleft hright hcover hcross
  refine ⟨⟨F.symm.trans G, fun i => ?_⟩,
    interior_pants_of_forest_banks T D label left right hleft hright hcover hcross hcuff⟩
  rw [← hF i, image_image]
  have he : (fun x : ForestZip T.cells removed => (F.symm.trans G) (F x)) =
      (G : ForestZip T.cells removed → pantsRegion) := by
    funext x
    change G (F.symm (F x)) = G x
    rw [F.symm_apply_apply]
  rw [he, hcuff i]
  exact hG (label i)

end Bolza.CutMeshPlanarNormalComparison

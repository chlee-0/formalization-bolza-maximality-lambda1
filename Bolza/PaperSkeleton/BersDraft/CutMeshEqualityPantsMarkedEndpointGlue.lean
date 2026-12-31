/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskComparison

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedEndpointGlue

open Set Metric Topology Function Convexity
open ThinPartFermi (Plane)
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsMarkedDiskComparison
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint CutMeshPlanarNormalRim

variable {Y S : Type} [TopologicalSpace Y] [TopologicalSpace S] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Use the sibling endpoint comparison on the chosen marked arcs to
transport the original tree cut, with every slot parameter retained. -/
theorem exists_treeCut_comparison_of_endpoint_equiv
    (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (d : S ≃ₜ Disk) (a : RetainedSlot M removed → unitInterval → S)
    (hrim : ∀ p t, (d (a p t)).val ∈ sphere (0 : Plane) 1)
    (hc : ∀ p, Continuous (a p)) (ha : ∀ p, Injective (a p))
    (hsep : ∀ p q, p ≠ q → ∀ s t, s ≠ 0 → s ≠ 1 → a p s ≠ a q t)
    (hEndpoint : ∀ (p q : RetainedSlot M removed) (i j : Fin 2),
      endPoint R (p, i) = endPoint R (q, j) ↔
        a p (edgeInterval (StdSimplex.single i)) = a q (edgeInterval (StdSimplex.single j))) :
    ∃ J : TreeCut R removed ≃ₜ S, ∀ p t,
      J (cutSide R removed p.val (edgeInterval.symm t)) = a p t := by
  obtain ⟨J, _, hJ⟩ := exists_marked_disk_comparison R D E hE d a hrim hc ha hsep hEndpoint
  exact ⟨E.trans J, hJ⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedEndpointGlue

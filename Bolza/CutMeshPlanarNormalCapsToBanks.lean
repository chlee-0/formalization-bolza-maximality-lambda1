/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalReferenceCapTransport
public import Bolza.CutMeshPlanarNormalReferenceBanks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCapsToBanks

open Set Topology
open ThinPartFermi (Plane)
open HyperbolicPants.PlanarPants
open PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison (modelCuff)
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalReferenceCaps
open CutMeshPlanarNormalReferenceCapTransport CutMeshPlanarNormalReferenceBanks

/-- A geometric placement with three labelled convex complementary caps
supplies the bank charts. The input records the actual embedded carrier
and cuff frontiers. -/
theorem exists_banks_from_convex_caps {Z ι : Type*} [TopologicalSpace Z]
    (f : Z → OnePoint Plane) (hf : IsEmbedding f) (cap : Fin 3 → Set Plane)
    (hdis : Pairwise (fun i j => Disjoint (cap i) (cap j)))
    (hcap : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty)
    (hr : range f = (⋃ i, includePlane '' interior (cap i))ᶜ)
    (label : ι → Fin 3) (cuff : ι → Set Z)
    (hc : ∀ i, f '' cuff i = includePlane '' frontier (cap (label i))) :
    ∃ left right : upper → Z,
      IsClosedEmbedding left ∧ IsClosedEmbedding right ∧
      range left ∪ range right = univ ∧
      (∀ p q, left p = right q ↔ p = q ∧ p.val.2 = 0) ∧
      ∀ i, cuff i =
        left '' (upperIn ⁻¹' modelCuff (label i)) ∪ right '' (lowerIn ⁻¹' modelCuff (label i)) := by
  obtain ⟨G, hG⟩ := exists_reference_cap_transport cap hdis hcap
  have hi (i : Fin 3) : G '' (includePlane '' interior (cap i)) = interior (refCap i) := by
    rw [← interior_includePlane_image, G.image_interior, hG i]
  have hfront (i : Fin 3) : G '' (includePlane '' frontier (cap i)) = frontier (refCap i) := by
    have hc' : frontier (includePlane '' cap i) = includePlane '' frontier (cap i) := by
      have hclosed : IsClosed (includePlane '' cap i) :=
        ((hcap i).1.image includePlane_embedding.continuous).isClosed
      calc
        frontier (includePlane '' cap i) = includePlane '' (cap i \ interior (cap i)) := by
          rw [frontier, hclosed.closure_eq, interior_includePlane_image,
            ← image_sdiff includePlane_embedding.injective]
        _ = includePlane '' frontier (cap i) := by
          rw [frontier, (hcap i).1.isClosed.closure_eq]
    rw [← hc', G.image_frontier, hG i]
  refine exists_banks_from_reference_embedding (G ∘ f) (G.isEmbedding.comp hf) ?_ label cuff ?_
  · rw [range_comp, hr, image_compl_eq G.bijective, image_iUnion]
    simp only [hi]
  · intro i
    rw [image_comp, hc i, hfront (label i)]

end Bolza.CutMeshPlanarNormalCapsToBanks

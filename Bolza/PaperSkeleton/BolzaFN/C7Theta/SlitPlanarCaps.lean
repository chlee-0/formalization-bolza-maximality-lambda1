/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalReferenceCapTransport
public import Bolza.CutMeshPlanarNormalReferenceCaps

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitPlanarCaps

open Set Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open CutMeshPlanarNormalPlaneInSphere
  (includePlane includePlane_embedding interior_includePlane_image)
open CutMeshPlanarNormalReferenceCaps (refCap refCap_complement_interiors)
open CutMeshPlanarNormalReferenceCapTransport (exists_reference_cap_transport)

/-- The spherical complement of three planar convex caps is the
repository's compact pants region. -/
theorem complement_homeomorphic (cap : Fin 3 → Set Plane)
    (hdis : Pairwise (fun i j => Disjoint (cap i) (cap j)))
    (hcap : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty) :
    Nonempty (((⋃ i, includePlane '' interior (cap i))ᶜ : Set (OnePoint Plane)) ≃ₜ pantsRegion) := by
  obtain ⟨F, hF⟩ := exists_reference_cap_transport cap hdis hcap
  have hi (i : Fin 3) : F '' (includePlane '' interior (cap i)) = interior (refCap i) := by
    rw [← interior_includePlane_image, F.image_interior, hF i]
  let P : pantsRegion → OnePoint Plane := fun p => includePlane p.val
  have hP : IsEmbedding P := includePlane_embedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range P = includePlane '' pantsRegion := by
    change range (includePlane ∘ (Subtype.val : pantsRegion → Plane)) = _
    rw [range_comp, Subtype.range_coe]
  have he : F '' ((⋃ i, includePlane '' interior (cap i))ᶜ : Set (OnePoint Plane)) = range P := by
    rw [image_compl_eq F.bijective, image_iUnion, hrange, ← refCap_complement_interiors]
    simp only [hi]
  exact ⟨(F.image _).trans ((Homeomorph.setCongr he).trans hP.toHomeomorph.symm)⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitPlanarCaps

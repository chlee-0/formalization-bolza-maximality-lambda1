/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoreDensity
public import Bolza.TorusTwoHoledCutPullToSideTopology
import Bolza.TorusTwoHoledCutOpenTraceMeasure

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutClippedCellCoverage

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutNativeFanCoverage
open TorusTwoHoledCutPullToSideTopology TorusTwoHoledCutCoreDensity
open TorusTwoHoledCutOpenTraceMeasure

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {f : ℕ}

/-- A native fan covering the side and tied to the face maps supplies
closed simplex coverage on the actual compact piece. -/
theorem closed_cover_of_native_faces
    (face : Fin f → C(FaceDomain, D.piece k)) (patch : Fin f → TrianglePatch X)
    (htrace : ∀ q, (patch q).face =ᵐ[PaperSkeleton.Model.volume X]
      pullToSide D k (face q '' positiveWeights))
    (hcover : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∈ D.side k → x ∈ ⋃ q, (patch q).face) :
    (⋃ q, range (face q)) = univ := by
  let K : Set (D.piece k) := ⋃ q, range (face q)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun q => (isCompact_range (face q).continuous).isClosed
  have htrace' : ∀ᵐ x ∂(PaperSkeleton.Model.volume X),
      ∀ q, x ∈ (patch q).face ↔ x ∈ pullToSide D k (face q '' positiveWeights) :=
    ae_all_iff.mpr htrace
  have hn : PaperSkeleton.Model.volume X (pullToSide D k Kᶜ) = 0 := by
    have he : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∉ pullToSide D k Kᶜ := by
      filter_upwards [htrace', hcover] with x ht hc hx
      obtain ⟨hxside, u, hu, he⟩ := hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp (hc hxside)
      obtain ⟨hx', z, ⟨t, _, ht'⟩, hz⟩ := (ht q).mp hq
      have hzu : z = u := Subtype.ext (hz.trans he.symm)
      exact hu (mem_iUnion.mpr ⟨q, t, ht'.trans hzu⟩)
    simpa only [not_not, setOf_mem_eq] using (ae_iff.mp he)
  have hInterior : ∀ z : interior (D.piece k), inclusion interior_subset z ∈ K := by
    intro z
    by_contra hz
    let x := (D.compress k).symm z
    have hx : x.val ∈ pullToSide D k Kᶜ := by
      refine ⟨x.property, inclusion interior_subset z, hz, ?_⟩
      exact congrArg Subtype.val ((D.compress k).apply_symm_apply z).symm
    exact (ne_of_gt (volume_open_pos X (pullToSide_isOpen hK.isOpen_compl) ⟨x.val, hx⟩)) hn
  have hclosed : IsClosed ((Subtype.val : D.piece k → X.carrier) '' K) := by
    letI pieceCompact : CompactSpace (D.piece k) := isCompact_iff_compactSpace.mp (D.pieceCompact k)
    exact (hK.isCompact.image continuous_subtype_val).isClosed
  have him : interior (D.piece k) ⊆ (Subtype.val : D.piece k → X.carrier) '' K :=
    fun z hz => ⟨inclusion interior_subset ⟨z, hz⟩, hInterior ⟨z, hz⟩, rfl⟩
  apply eq_univ_iff_forall.mpr
  intro y
  obtain ⟨z, hz, hzy⟩ := closure_minimal him hclosed (piece_subset_closure_interior D k y.property)
  have he : z = y := Subtype.ext hzy
  change y ∈ K
  rwa [← he]

end Bolza.TorusTwoHoledCutClippedCellCoverage

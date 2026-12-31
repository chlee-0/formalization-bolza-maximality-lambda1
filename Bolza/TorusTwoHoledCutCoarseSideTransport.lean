/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedTriangles
public import Bolza.TorusSideHandleClippedBaseContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
import Bolza.PaperSkeleton.BersDraft.CutMeshFanBases
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonBoundary
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoarseSideTransport

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeSupport CutMeshFanBases CutMeshTriangleBoundary
open CutTopologyPolygonBoundary
open ThinPartFanTriangles ThinPartNativeHalfspaces
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusSideHandleClippedBaseData TorusSideHandleClippedBaseContact
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- Native match of unordered coarse side endpoints at a projected contact. -/
def CoarseSideTransport (P : MarkedClipping c o) : Prop :=
  ∀ (p r : Face P) {a b j l u v : ℍ},
    s(a, b) ∈ triangleEdges (nativeTriangle P p) →
    s(j, l) ∈ triangleEdges (nativeTriangle P r) →
    u ∈ openSpoke a b → v ∈ openSpoke j l → X.projection u = X.projection v →
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u = v ∧
      s((g : ℍ ≃ᵢ ℍ) a, (g : ℍ ≃ᵢ ℍ) b) = s(j, l)

/-- Radial contact exclusions and endpoint comparison for
the clipping used by this mesh. -/
structure RadialContact (P : MarkedClipping c o) : Prop where
  not_frontier : ∀ {p r : Face P} {a u v : ℍ},
    coordinates a ∈ frontier (weakRegion P.axes o (P.center p.1).val) →
    u ∈ openSpoke (P.center p.1).val a → v ∈ (nativeTriangle P r).region →
    X.projection u = X.projection v →
    coordinates v ∉ frontier (weakRegion P.axes o (P.center r.1).val)
  eq_ends : ∀ {p r : Face P} {a b u v : ℍ},
    coordinates a ∈ frontier (weakRegion P.axes o (P.center p.1).val) →
    coordinates b ∈ frontier (weakRegion P.axes o (P.center r.1).val) →
    u ∈ openSpoke (P.center p.1).val a → v ∈ openSpoke (P.center r.1).val b →
    v ∈ (nativeTriangle P r).region → X.projection u = X.projection v →
    u = v ∧ p.1 = r.1 ∧ a = b

private theorem edge_pair_cases (P : MarkedClipping c o) (p : Face P) {a b : ℍ}
    (h : s(a, b) ∈ triangleEdges (nativeTriangle P p)) :
    s(a, b) = s(baseLeft p.2, baseRight p.2) ∨
      ∃ z : ℍ, s(a, b) = s((P.center p.1).val, z) ∧
        coordinates z ∈ frontier (weakRegion P.axes o (P.center p.1).val) := by
  change s(a, b) ∈
    ({s((P.center p.1).val, baseLeft p.2), s(baseLeft p.2, baseRight p.2),
      s(baseRight p.2, (P.center p.1).val)} : Set (Sym2 ℍ)) at h
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h
  · exact Or.inr ⟨baseLeft p.2, h, clipped_base_mem_frontier P p
      ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _))⟩
  · exact Or.inl h
  · exact Or.inr ⟨baseRight p.2, h.trans (Sym2.eq_swap (a := baseRight p.2) (b := (P.center p.1).val)),
      clipped_base_mem_frontier P p ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))⟩

private theorem deck_pair_congr (g : ℍ ≃ᵢ ℍ) {a b j l : ℍ}
    (h : s(a, b) = s(j, l)) : s(g a, g b) = s(g j, g l) := by
  simpa only [Sym2.map_mk] using congrArg (Sym2.map g) h

/-- The checked base transport handles the base case. The shared
radial lemmas exclude a mixed contact and match radial sides in the
same native lift. -/
theorem coarse_side_transport_of_upstream (P : MarkedClipping c o)
    (radial : RadialContact P) : CoarseSideTransport P := by
  intro p r a b j l u v hp hr hu hv he
  have huR := edge_spoke_subset_region hp (openSpoke_subset_spoke a b hu)
  have hvR := edge_spoke_subset_region hr (openSpoke_subset_spoke j l hv)
  rcases edge_pair_cases P p hp with hbase | ⟨z, hz, hzf⟩
  all_goals rcases edge_pair_cases P r hr with hbase' | ⟨w, hw, hwf⟩
  · obtain ⟨g, hg, h⟩ := clipped_base_pair_of_projected_contact P
      ((openSpoke_eq_of_pair_eq hbase).le hu) ((openSpoke_eq_of_pair_eq hbase').le hv) he
    exact ⟨g, hg, (deck_pair_congr (g : ℍ ≃ᵢ ℍ) hbase).trans (h.trans hbase'.symm)⟩
  · have hu' := (openSpoke_eq_of_pair_eq hbase).le hu
    exact (radial.not_frontier (p := r) (r := p) hwf ((openSpoke_eq_of_pair_eq hw).le hv)
      huR he.symm (clipped_base_mem_frontier P p (openSpoke_subset_spoke _ _ hu'))).elim
  · have hv' := (openSpoke_eq_of_pair_eq hbase').le hv
    exact (radial.not_frontier (p := p) (r := r) hzf ((openSpoke_eq_of_pair_eq hz).le hu)
      hvR he (clipped_base_mem_frontier P r (openSpoke_subset_spoke _ _ hv'))).elim
  · obtain ⟨huv, hpr, hzw⟩ := radial.eq_ends (p := p) (r := r) hzf hwf
      ((openSpoke_eq_of_pair_eq hz).le hu) ((openSpoke_eq_of_pair_eq hw).le hv) hvR he
    have h : s((P.center p.1).val, z) = s((P.center r.1).val, w) := by rw [hpr, hzw]
    exact ⟨1, huv, hz.trans (h.trans hw.symm)⟩

end Bolza.TorusTwoHoledCutCoarseSideTransport

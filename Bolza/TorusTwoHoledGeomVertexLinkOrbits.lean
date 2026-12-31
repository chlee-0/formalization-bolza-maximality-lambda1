/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomOrientedEndSewing
public import Bolza.TorusTwoHoledGeomIndexedCornerChains
import Bolza.CutMeshPlanarNormalEndpoint
import Bolza.TorusTwoHoledCutVertexOrbits
public import Bolza.TorusSideHandleSlotOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomVertexLinkOrbits

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres (interiorLabels)
open TorusTwoHoledCutCappedParity TorusTwoHoledCutOrientedSlots
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh TorusTwoHoledCutVertexOrbits
open TorusTwoHoledGeomVertexDarts TorusTwoHoledGeomIndexedCornerChains
open TorusTwoHoledGeomOrientedEndSewing TorusSideHandleSlotOrientation
open CutMeshPlanarNormalEndpoint (parameter_is_endpoint_of_vertex)

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private def InOrbit (O : OrientedSlots M) (d : Fin e × Bool) (x : FacePoints f) : Prop :=
  ∃ q i, x = ⟨q, StdSimplex.single i⟩ ∧
    (faceNext O * edgeReversal e).SameCycle d (cornerDart O q i)

private theorem inOrbit_corner (O : OrientedSlots M) (d : Fin e × Bool) (q : Fin f) (i : Fin 3) :
    InOrbit O d ⟨q, StdSimplex.single i⟩ ↔
      (faceNext O * edgeReversal e).SameCycle d (cornerDart O q i) := by
  constructor
  · rintro ⟨r,j,h,ho⟩
    have he : q = r := congrArg Sigma.fst h
    subst r
    have hj : i = j := StdSimplex.single_injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact hj.symm ▸ ho
  · exact fun h => ⟨q,i,rfl,h⟩

private theorem side_preserves_orbit (R : CellRealization K M) (O : OrientedSlots M)
    (sense : Fin f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (hpaired : ∀ a ∉ M.boundaryEdges, ∀ p q : Fin f × Fin 3,
      p ∈ edgeSlots M.faceEdge a → q ∈ edgeSlots M.faceEdge a → p ≠ q →
      faceSlotSign R sense p + faceSlotSign R sense q = 0)
    (d : Fin e × Bool) {x y : FacePoints f} (hs : sideIdentification R (interiorLabels M) x y)
    (hu : InOrbit O d x) : InOrbit O d y := by
  obtain ⟨p,q,t,hi,he,rfl,rfl⟩ := hs
  by_cases hpq : p = q
  · simpa only [hpq] using hu
  have hvertex : ∃ a : Fin v, R.edgeMap (M.faceEdge p.1 p.2) t = R.vertexPoint a := by
    obtain ⟨u,i,hxi,_⟩ := hu
    refine ⟨M.corner u i, ?_⟩
    rw [← facePoint_slotPoint, hxi]
    exact R.faceVertex u i
  obtain ⟨a,hval⟩ := hvertex
  obtain ⟨j,rfl⟩ := parameter_is_endpoint_of_vertex R hval
  have hc := hpaired (M.faceEdge p.1 p.2) (Finset.mem_sdiff.mp hi).2 p q
    ((mem_edgeSlots _ _ _).mpr rfl) ((mem_edgeSlots _ _ _).mpr he.symm) hpq
  obtain ⟨r,l,hr,hl,horbit⟩ := sewn_endpoints_sameCycle R O sense hsense hface p q he hpq hc j
  rw [hr] at hu
  rw [hl, inOrbit_corner]
  exact ((inOrbit_corner O d p.1 r).mp hu).trans horbit

private theorem reverse_side (R : CellRealization K M) {x y : FacePoints f}
    (h : sideIdentification R (interiorLabels M) x y) : sideIdentification R (interiorLabels M) y x := by
  obtain ⟨p,q,t,hi,he,hx,hy⟩ := h
  exact ⟨q,p,t,he ▸ hi,he.symm,hy,hx⟩

private theorem corner_chain_preserves_orbit (R : CellRealization K M) (O : OrientedSlots M)
    (sense : Fin f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (hpaired : ∀ a ∉ M.boundaryEdges, ∀ p q : Fin f × Fin 3,
      p ∈ edgeSlots M.faceEdge a → q ∈ edgeSlots M.faceEdge a → p ≠ q →
      faceSlotSign R sense p + faceSlotSign R sense q = 0)
    (d : Fin e × Bool) {x y : FacePoints f}
    (h : Relation.EqvGen (sideIdentification R (interiorLabels M)) x y) :
    InOrbit O d x ↔ InOrbit O d y := by
  induction h with
  | rel x y h =>
    exact ⟨side_preserves_orbit R O sense hsense hface hpaired d h,
      side_preserves_orbit R O sense hsense hface hpaired d (reverse_side R h)⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ hxy hyz => exact hxy.trans hyz

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- All darts at the same vertex lie in a single orbit when the face
orientations come from the paired attaching signs. The latter retain
the two endpoint indices even for a loop edge. -/
theorem vertex_links_of_indexed_faces (T : RealizedPiece D k) (O : OrientedSlots T.mesh)
    (sense : Fin T.f → ℤ) (hsense : ∀ q, sense q ^ 2 = 1)
    (hface : ∀ q, O.facePositive q = if sense q = 1 then true else false)
    (hpaired : ∀ a ∉ T.mesh.boundaryEdges, ∀ p q : Fin T.f × Fin 3,
      p ∈ edgeSlots T.mesh.faceEdge a → q ∈ edgeSlots T.mesh.faceEdge a → p ≠ q →
      faceSlotSign T.cells sense p + faceSlotSign T.cells sense q = 0)
    (hrev : ∀ p, tail O (edgeReversal T.e p) = tail O (faceNext O p))
    {p q : Fin T.e × Bool} (htail : tail O p = tail O q) :
    (faceNext O * edgeReversal T.e).SameCycle p q := by
  obtain ⟨a,i,hp⟩ := sameCycle_cornerDart O p
  obtain ⟨b,j,hq⟩ := sameCycle_cornerDart O q
  have h : tail O (cornerDart O a i) = tail O (cornerDart O b j) :=
    (tail_eq_of_sameCycle O hrev hp).symm.trans (htail.trans (tail_eq_of_sameCycle O hrev hq))
  rw [cornerDart_tail, cornerDart_tail] at h
  have hc := indexed_corner_chain T a b i j h
  have ha : InOrbit O p ⟨a, StdSimplex.single i⟩ := (inOrbit_corner O p a i).mpr hp
  have hb := (corner_chain_preserves_orbit T.cells O sense hsense hface hpaired p hc).mp ha
  exact ((inOrbit_corner O p b j).mp hb).trans hq.symm

end Bolza.TorusTwoHoledGeomVertexLinkOrbits

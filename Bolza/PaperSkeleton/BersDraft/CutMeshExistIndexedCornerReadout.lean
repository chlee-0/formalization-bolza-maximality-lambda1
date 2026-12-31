/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedBankStar
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedInteriorGraph
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedVertexLifts
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedInteriorAngles
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCycleVertexTrace
import Bolza.TorusTwoHoledCutClippedTriangles
import Bolza.TorusTwoHoledCutPolygonFibres
import Bolza.PaperSkeleton.Straightening.AxisTranslations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedCornerReadout

open Set Metric Topology Model Geodesics Convexity MeasureTheory
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk CutMeshEqualityPantsCellStrata
open CutMeshEqualityPantsNativeRefinement CutMeshExistNativeSimplex CutMeshExistRefinedFaceLabels
open CutMeshExistIndexedDevelopedGraph CutMeshExistNumberedVertexLifts
open CutMeshExistIndexedSignedLift CutMeshExistIndexedBankStar CutMeshExistIndexedInteriorGraph
open CutMeshExistIndexedSignedCover CutMeshExistIndexedBankGerm CutMeshExistNativeStarRegion
open CutMeshExistNumberedInteriorAngles CutMeshExistDevelopedPatchAngles CutMeshExistDevelopedCornersDisjoint
open CutMeshIncidenceCounts CutTopologyTriangleProjection
open CutMeshExistCycleVertexTrace
open CutTopologyCellRegions CutTopologyPolygonInteriorDomain
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutPolygonFibres (polygonProjection_eq_of_closed_eq)
open scoped UpperHalfPlane BigOperators

variable {Y : Type} [TopologicalSpace Y]
variable {v e f b : ℕ} {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- A point of a closed simplex mapping to a numbered vertex is a
literal simplex corner with that number. The open CW cells fix the stratum. -/
theorem faceMap_vertex_fibre (R : CellRealization K M) (j : Fin f) (s : FaceDomain) (a : Fin v)
    (he : R.faceMap j s = R.vertexPoint a) :
    ∃ i : Fin 3, s = StdSimplex.single i ∧ M.corner j i = a := by
  suffices h : ∀ p : FacePoints f, facePoint R p = R.vertexPoint a →
      ∃ i : Fin 3, p.2 = StdSimplex.single i ∧ M.corner p.1 i = a from h ⟨j, s⟩ he
  intro p hp
  obtain ⟨l, hl⟩ := exists_cellStratum R p
  let m : CellLabel K := ⟨0, R.vertexCell a⟩
  have hm : R.vertexPoint a ∈ K.map m.1 m.2 '' Metric.ball 0 1 :=
    (R.vertexOpenCell a).le (mem_singleton _)
  have hEq : l = m := by
    by_contra hne
    exact Set.disjoint_left.mp (K.pairwiseDisjoint' (mem_univ l) (mem_univ m) hne)
      (stratum_mem_openCell R hl) (hp.symm ▸ hm)
  cases hl with
  | corner q i => exact ⟨i, rfl, R.vertexCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)⟩
  | side q t ht => exact Nat.noConfusion (congrArg (fun p : CellLabel K => p.1) hEq)
  | face q t ht => exact Nat.noConfusion (congrArg (fun p : CellLabel K => p.1) hEq)

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {C : CompatibleCore A} {P : MarkedClipping c o} {d : ℕ} {k : Fin C.core.count}
variable {K₀ : CWComplex (univ : Set (C.core.piece k))} {M₀ : SurfaceMesh v e f b}

abbrev IndexedCornerOccurrence (M : SurfaceMesh v e f b) (a : Fin v) :=
  {p : Fin f × Fin 3 // M.corner p.1 p.2 = a}

theorem leafChart_corner (q : RefinedFace P d) (i : Fin 3) :
    (leafChart q (StdSimplex.single i)).val = nativeCorner q.2.val i :=
  nativeSimplexChart_corner _ _ _
    (NativeTriangle.descendant_det_ne (triangle_nondegenerate P q.1) q.2.property) i

/-- At a numbered indexed cut vertex, a developed leaf through its
actual cut point is an occurrence of the same numbered corner. -/
theorem indexed_corner_of_graph (G : ∀ S : regions P.axes o, ClosedPolygon C.compression P S)
    (label : regions P.axes o → Fin C.core.count)
    (hside : ∀ S u, ThinPartNativeHalfspaces.coordinates u ∈ interior S.val → X.projection u ∈ C.core.side (label S))
    (φ : Fin f ≃ {q : RefinedFace P d // label q.1.1 = k}) (R : CellRealization K₀ M₀)
    (hface : ∀ j t, (R.faceMap j t).val =
      (G (φ j).val.1.1).map (polygonPoint (φ j).val t))
    (a : Fin v) (q : RefinedFace P d) (g : X.group) (z : ℍ)
    (hg : (z, (R.vertexPoint a).val) ∈ indexedGraph G q g) :
    ∃ p : IndexedCornerOccurrence M₀ a, (φ p.val.1).val = q ∧
      (g : ℍ ≃ᵢ ℍ) (nativeCorner q.2.val p.val.2) = z := by
  obtain ⟨w, hw⟩ := hg
  let t := (leafChart q).symm w
  have hcut : (G q.1.1).map (polygonPoint q t) = (R.vertexPoint a).val := congrArg Prod.snd hw
  have hp : (R.vertexPoint a).val ∈ C.core.piece (label q.1.1) :=
    hcut ▸ closed_polygon_in_piece C (G q.1.1) (label q.1.1) (hside q.1.1) (polygonPoint q t)
  have hlabel : label q.1.1 = k := by
    by_contra hn
    exact Set.disjoint_left.mp (C.core.pieceDisjoint hn) hp (R.vertexPoint a).property
  obtain ⟨j, hj⟩ := φ.surjective ⟨q, hlabel⟩
  have hq : (φ j).val = q := congrArg Subtype.val hj
  subst q
  have he : R.faceMap j t = R.vertexPoint a := Subtype.ext ((hface j t).trans hcut)
  obtain ⟨i, hi, hi'⟩ := faceMap_vertex_fibre R j t a he
  have hnative : nativeCorner (φ j).val.2.val i = w.val := by
    rw [← leafChart_corner, ← hi]
    exact congrArg Subtype.val ((leafChart (φ j).val).apply_symm_apply w)
  have hz : (g : ℍ ≃ᵢ ℍ) w.val = z := congrArg Prod.fst hw
  exact ⟨⟨(j, i), hi'⟩, rfl, (congrArg (g : ℍ ≃ᵢ ℍ) hnative).trans hz⟩

/-- Read the same finite star on the numbered CW corners using the
checked closed polygon fibre identity of the indexed cut. -/
theorem indexedGraph_reindex
    (G : ∀ S : regions P.axes o, ClosedPolygon C.compression P S)
    (label : regions P.axes o → Fin C.core.count)
    (hside : ∀ S u, ThinPartNativeHalfspaces.coordinates u ∈ interior S.val → X.projection u ∈ C.core.side (label S))
    (φ : Fin f ≃ {q : RefinedFace P d // label q.1.1 = k}) (R : CellRealization K₀ M₀)
    (hface : ∀ j t, (R.faceMap j t).val =
      (G (φ j).val.1.1).map (polygonPoint (φ j).val t))
    (a : Fin v) (z : ℍ)
    (hroot : ∃ (q : RefinedFace P d) (g : X.group), (z, (R.vertexPoint a).val) ∈ indexedGraph G q g) :
    ∃ g : IndexedCornerOccurrence M₀ a → X.group,
      (∀ p, (g p : ℍ ≃ᵢ ℍ) (nativeCorner (φ p.val.1).val.2.val p.val.2) = z) ∧
      ∀ u : ℍ,
        (∃ (q : RefinedFace P d) (j : X.group), (z, (R.vertexPoint a).val) ∈ indexedGraph G q j ∧
          u ∈ (j : ℍ ≃ᵢ ℍ) '' q.2.val.region) ↔
        ∃ p : IndexedCornerOccurrence M₀ a, u ∈ (g p : ℍ ≃ᵢ ℍ) '' (φ p.val.1).val.2.val.region := by
  obtain ⟨q, j, w, hw⟩ := hroot
  have hwz : (j : ℍ ≃ᵢ ℍ) w.val = z := congrArg Prod.fst hw
  have hwcut : indexedLeafMap G q w = (R.vertexPoint a).val := congrArg Prod.snd hw
  let I := IndexedCornerOccurrence M₀ a
  let leaf (p : I) := (φ p.val.1).val
  let point (p : I) := leafChart (leaf p) (StdSimplex.single p.val.2)
  have hpoint (p : I) : indexedLeafMap G (leaf p) (point p) = (R.vertexPoint a).val := by
    unfold indexedLeafMap point
    rw [(leafChart (leaf p)).symm_apply_apply]
    exact (hface p.val.1 (StdSimplex.single p.val.2)).symm.trans
      (congrArg Subtype.val ((R.faceVertex p.val.1 p.val.2).trans
        (congrArg R.vertexPoint p.property)))
  have hproj (p : I) : X.projection (point p).val = X.projection z := by
    have h := polygonProjection_eq_of_closed_eq (G (leaf p).1.1) (G q.1.1)
      (polygonPoint (leaf p) ((leafChart (leaf p)).symm (point p)))
      (polygonPoint q ((leafChart q).symm w)) ((hpoint p).trans hwcut.symm)
    rw [project_polygonPoint, project_polygonPoint,
      (leafChart (leaf p)).apply_symm_apply, (leafChart q).apply_symm_apply] at h
    exact h.trans ((ClosedGeodesicsLoops.projection_invariant X j w.val).symm.trans
      (congrArg X.projection hwz))
  let g (p : I) := (existsUnique_deck_center (hproj p)).exists.choose
  have hg (p : I) : (g p : ℍ ≃ᵢ ℍ) (point p).val = z :=
    (existsUnique_deck_center (hproj p)).exists.choose_spec
  have hcenter (p : I) : (g p : ℍ ≃ᵢ ℍ) (nativeCorner (leaf p).2.val p.val.2) = z :=
    (congrArg (g p : ℍ ≃ᵢ ℍ) (leafChart_corner (leaf p) p.val.2).symm).trans (hg p)
  refine ⟨g, hcenter, fun u => ?_⟩
  constructor
  · rintro ⟨r, j', hj', hu⟩
    obtain ⟨p, hleaf, hctr⟩ := indexed_corner_of_graph (C := C) G label hside φ R hface a r j' z hj'
    subst r
    have he : j' = g p := Straightening.AxisTranslations.deck_eval_injective X _ (hctr.trans (hcenter p).symm)
    exact ⟨p, he ▸ hu⟩
  · rintro ⟨p, hp⟩
    exact ⟨leaf p, g p, ⟨point p, Prod.ext (hg p) (hpoint p)⟩, hp⟩

private theorem indexed_numbered_sum (M : SurfaceMesh v e f b)
    (T : Fin f → NativeTriangle) (patch : Fin f → TrianglePatch X)
    (hpatch : ∀ j, (patch j).x = (T j).x ∧ (patch j).p = (T j).y ∧ (patch j).q = (T j).z)
    (hdis : Pairwise fun j l => AEDisjoint (Model.volume X) (patch j).face (patch l).face)
    (a : Fin v) (g : IndexedCornerOccurrence M a → X.group) (z : ℍ) (θ : Option Real.Angle)
    (hcenter : ∀ p, (g p : ℍ ≃ᵢ ℍ) (nativeCorner (T p.val.1) p.val.2) = z)
    {r : ℝ} (hr : 0 < r)
    (hcover : ∀ u ∈ ball z r,
      (∃ p : IndexedCornerOccurrence M a, u ∈ (g p : ℍ ≃ᵢ ℍ) '' (T p.val.1).region) ↔ u ∈ starRegion z θ) :
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
      (fun p => M.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if θ.isSome then Real.pi else 2 * Real.pi := by
  let I := IndexedCornerOccurrence M a
  letI occurrenceFintype := Fintype.ofFinite I
  have hc (p : I) : (g p : ℍ ≃ᵢ ℍ) (patchVertex (patch p.val.1) p.val.2) = z :=
    (congrArg (g p : ℍ ≃ᵢ ℍ) (patchVertex_eq_nativeCorner _ _ (hpatch p.val.1) p.val.2)).trans (hcenter p)
  have hd := developed_corner_interiors_disjoint patch (fun p : I => p.val.1) (fun p => p.val.2)
    g z (fun _ _ h => Subtype.ext h) hdis hc
  have he (p : I) : developedTriangle (patch p.val.1) p.val.2 (g p) =
      (g p : ℍ ≃ᵢ ℍ) '' (T p.val.1).region :=
    developedTriangle_eq_native_image _ _ (hpatch p.val.1) p.val.2 (g p)
  calc
    _ = ∑ p : I, (patch p.val.1).angle p.val.2 :=
      Finset.sum_subtype (p := fun p : Fin f × Fin 3 => M.corner p.1 p.2 = a)
        _ (fun _ => by simp) _
    _ = _ := patch_angle_sum_of_developed_star (fun p : I => patch p.val.1) (fun p => p.val.2)
      (fun p => (g p : ℍ ≃ᵢ ℍ)) z θ hr hc hd (by simpa only [he] using hcover)

/-- The boundary vertex numbering is read from the given signed cycle
traces, on the actual compact piece. -/
theorem indexed_boundaryVertices_iff_bank (R : CellRealization K₀ M₀)
    (cuffLabel : Fin b ≃ {j : Fin n × Bool // C.core.incident j = k})
    (cuffTrace : ∀ i, (⋃ j, range (fun t : EdgeDomain => (R.edgeMap ((M₀.cycle i).edge j) t).val)) =
      bank A (cuffLabel i).val) (a : Fin v) :
    a ∈ boundaryVertices M₀ ↔ ∃ j : Fin n × Bool, (R.vertexPoint a).val ∈ bank A j := by
  rw [boundaryVertices_iff_cycle_trace R]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.mp hi
    exact ⟨(cuffLabel i).val, (cuffTrace i).le (mem_iUnion.mpr ⟨j, t, congrArg Subtype.val ht⟩)⟩
  · rintro ⟨b', hb'⟩
    have ho : (R.vertexPoint a).val ∈ C.core.piece (C.core.incident b') :=
      ((C.core.pieceBoundary (C.core.incident b')).symm.le (mem_iUnion.mpr ⟨⟨b', rfl⟩, hb'⟩)).1
    have hbk : C.core.incident b' = k := by
      by_contra hn
      exact Set.disjoint_left.mp (C.core.pieceDisjoint hn) ho (R.vertexPoint a).property
    let i := cuffLabel.symm ⟨b', hbk⟩
    have he : (cuffLabel i).val = b' := congrArg Subtype.val (cuffLabel.apply_symm_apply ⟨b', hbk⟩)
    have h : (R.vertexPoint a).val ∈ ⋃ j,
        range (fun t : EdgeDomain => (R.edgeMap ((M₀.cycle i).edge j) t).val) :=
      (cuffTrace i).symm.le (he.symm ▸ hb')
    obtain ⟨j, t, ht⟩ := mem_iUnion.mp h
    exact ⟨i, mem_iUnion.mpr ⟨j, t, Subtype.ext ht⟩⟩

/-- The literal indexed mesh angle field for the numbered realization
with its actual closed leaf maps and signed cycle traces. -/
theorem indexed_vertexAngle
    (G : ∀ S : regions P.axes o, ClosedPolygon C.compression P S)
    (label : regions P.axes o → Fin C.core.count)
    (hside : ∀ S u, ThinPartNativeHalfspaces.coordinates u ∈ interior S.val → X.projection u ∈ C.core.side (label S))
    (φ : Fin f ≃ {q : RefinedFace P d // label q.1.1 = k}) (R : CellRealization K₀ M₀)
    (hface : ∀ j t, (R.faceMap j t).val =
      (G (φ j).val.1.1).map (polygonPoint (φ j).val t))
    (cuffLabel : Fin b ≃ {j : Fin n × Bool // C.core.incident j = k})
    (cuffTrace : ∀ i, (⋃ j, range (fun t : EdgeDomain => (R.edgeMap ((M₀.cycle i).edge j) t).val)) =
      bank A (cuffLabel i).val)
    (patch : Fin f → TrianglePatch X)
    (hpatch : ∀ j, (patch j).x = (φ j).val.2.val.x ∧ (patch j).p = (φ j).val.2.val.y ∧
      (patch j).q = (φ j).val.2.val.z)
    (hdis : Pairwise fun j l => AEDisjoint (Model.volume X) (patch j).face (patch l).face)
    (a : Fin v) :
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
      (fun p => M₀.corner p.1 p.2 = a), (patch p.1).angle p.2) =
      if a ∈ boundaryVertices M₀ then Real.pi else 2 * Real.pi := by
  have hboundary := indexed_boundaryVertices_iff_bank (C := C) R cuffLabel cuffTrace a
  by_cases hb : a ∈ boundaryVertices M₀
  · rw [if_pos hb]
    obtain ⟨j, hj⟩ := hboundary.mp hb
    obtain ⟨z, hz, hzy⟩ := exists_indexedSigned_lift_of_bank A j hj
    have hroot := exists_indexedGraph_at_signed P d G j z
    rw [hzy] at hroot
    obtain ⟨g, hg, hreindex⟩ := indexedGraph_reindex (C := C) G label hside φ R hface
      a z.val hroot
    obtain ⟨θ, r, hr, hcover⟩ := exists_indexedBankStar_halfPlane_cover G j z (d := d) hz
    refine indexed_numbered_sum M₀ (fun q => (φ q).val.2.val) patch hpatch hdis a g z.val (some θ) hg hr ?_
    intro u hu
    rw [← hreindex u, ← hcover u hu]
    constructor
    · rintro ⟨q, j', hq, hu'⟩
      refine ⟨⟨(q, j'), ?_⟩, hu'⟩
      change (z.val, indexedSignedChart A j z) ∈ indexedGraph G q j'
      rwa [hzy]
    · rintro ⟨p, hp⟩
      have he : (z.val, indexedSignedChart A j z) ∈ indexedGraph G p.val.1 p.val.2 := p.property
      rw [hzy] at he
      exact ⟨p.val.1, p.val.2, he, hp⟩
  · rw [if_neg hb]
    have hi : (R.vertexPoint a).val ∈ interior (C.core.piece k) := by
      by_contra hn
      obtain ⟨j, hj⟩ := mem_iUnion.mp ((C.core.pieceBoundary k).le ⟨(R.vertexPoint a).property, hn⟩)
      exact hb (hboundary.mpr ⟨j.val, hj⟩)
    let y := (C.core.compress k).symm ⟨(R.vertexPoint a).val, hi⟩
    obtain ⟨z, hz⟩ := projection_surjective X y.val
    have hzS : X.projection z ∈ C.core.side k := hz.symm ▸ y.property
    have hzy : (C.core.compress k ⟨X.projection z, hzS⟩).val = (R.vertexPoint a).val := by
      have he : (⟨X.projection z, hzS⟩ : C.core.side k) = y := Subtype.ext hz
      rw [he]
      exact congrArg Subtype.val ((C.core.compress k).apply_symm_apply ⟨(R.vertexPoint a).val, hi⟩)
    obtain ⟨r, hr, hcover⟩ := exists_indexedInterior_developed_cover C P d G k z hzS
    have hroot : ∃ (q : RefinedFace P d) (g : X.group),
        (z, (R.vertexPoint a).val) ∈ indexedGraph G q g := by
      obtain ⟨q, g, h, _⟩ := hcover z (mem_ball_self hr)
      exact ⟨q, g, hzy ▸ h⟩
    obtain ⟨g, hg, hreindex⟩ := indexedGraph_reindex (C := C) G label hside φ R hface
      a z hroot
    refine indexed_numbered_sum M₀ (fun q => (φ q).val.2.val) patch hpatch hdis a g z none hg hr ?_
    intro u hu
    constructor
    · intro _
      exact mem_univ u
    · intro _
      obtain ⟨q, j', hq, hu'⟩ := hcover u hu
      exact (hreindex u).mp ⟨q, j', hzy ▸ hq, hu'⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedCornerReadout

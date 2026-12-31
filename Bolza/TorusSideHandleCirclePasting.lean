/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiQuotient
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
import Bolza.TorusSideHandleCompactPasting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCirclePasting

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- The real linear edge lift reduced modulo one. -/
def edgeRamp (n : ℤ) (s : EdgeDomain) : UnitAddCircle :=
  (((n : ℝ) * (edgeInterval s : ℝ) : ℝ) : UnitAddCircle)

private theorem edgeRamp_at_vertex (n : ℤ) (i : Fin 2) : edgeRamp n (StdSimplex.single i) = 0 := by
  have hi : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl
  · simp [edgeRamp, edgeInterval_single_zero]
  · rw [edgeRamp, edgeInterval_single_one]
    change (((n : ℝ) * 1 : ℝ) : UnitAddCircle) = 0
    rw [mul_one]
    have h := (ThinPartFermiQuotient.circle_eq_iff 0 (n : ℝ)).mpr ⟨n, (zero_add _).symm⟩
    simpa using h.symm

variable (R : CellRealization K M) (w : Fin e → ℤ) (G : Fin f → C(FaceDomain, UnitAddCircle))

/-- A circle map on each face has the prescribed ramp on each actual
attaching edge. -/
def FaceRamps : Prop :=
  ∀ q i s, G q (StdSimplex.map (sideCorner i) s) =
    edgeRamp (w (M.faceEdge q i)) (R.edgeParameter q i s)

private theorem face_value_at_corner (hside : FaceRamps R w G) (q : Fin f) (i : Fin 3) :
    G q (StdSimplex.single i) = 0 := by
  have h := hside q i (StdSimplex.single 0)
  rw [StdSimplex.map_single] at h
  change G q (StdSimplex.single i) = _ at h
  obtain ⟨j, hj⟩ := edge_homeomorph_vertex (R.edgeParameter q i) 0
  rw [hj, edgeRamp_at_vertex] at h
  exact h

private theorem face_value_at_slot (hside : FaceRamps R w G) (p : Fin f × Fin 3) (s : EdgeDomain) :
    G p.1 (slotPoint R p s).2 = edgeRamp (w (M.faceEdge p.1 p.2)) s := by
  change G p.1 (StdSimplex.map (sideCorner p.2) ((R.edgeParameter p.1 p.2).symm s)) = _
  rw [hside p.1 p.2, Homeomorph.apply_symm_apply]

private theorem face_values_agree (hside : FaceRamps R w G) {x y : FacePoints f}
    (hxy : facePoint R x = facePoint R y) :
    G x.1 x.2 = G y.1 y.2 := by
  obtain ⟨l, hx⟩ := exists_cellStratum R x
  obtain ⟨m, hy⟩ := exists_cellStratum R y
  have he := stratum_label_eq R hx hy hxy
  cases hx <;> cases hy <;> try solve
    | have hdim := congrArg (fun u : CellLabel K => u.1) he
      simp at hdim
  next q i r j =>
    exact (face_value_at_corner R w G hside q i).trans (face_value_at_corner R w G hside r j).symm
  next p s hs q t ht =>
    have hab := R.edgeCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    rw [facePoint_slotPoint, facePoint_slotPoint, ← hab] at hxy
    have hst := R.edgeInjOn _ hs ht hxy
    refine (face_value_at_slot R w G hside p s).trans ?_
    rw [hab, hst]
    exact (face_value_at_slot R w G hside q t).symm
  next q s hs r t ht =>
    have hqr := R.faceCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    subst r
    have hst := R.faceInjOn q hs ht hxy
    exact congrArg (G q) hst

private theorem vertex_of_face_point {x : FacePoints f} {i : Fin v}
    (hxi : facePoint R x = R.vertexPoint i) : ∃ q j, x = ⟨q, StdSimplex.single j⟩ := by
  obtain ⟨l, hx⟩ := exists_cellStratum R x
  have hi : facePoint R x ∈ K.map 0 (R.vertexCell i) '' Metric.ball 0 1 := by
    rw [hxi, ← R.vertexOpenCell]
    exact mem_singleton _
  have hl : l = (⟨0, R.vertexCell i⟩ : CellLabel K) := by
    by_contra hne
    exact Set.disjoint_left.mp (K.pairwiseDisjoint' (mem_univ l) (mem_univ _) hne)
      (stratum_mem_openCell R hx) hi
  cases hx with
  | corner q j => exact ⟨q, j, rfl⟩
  | side p t ht =>
    have hdim := congrArg (fun c : CellLabel K => c.1) hl
    simp at hdim
  | face q t ht =>
    have hdim := congrArg (fun c : CellLabel K => c.1) hl
    simp at hdim

/-- Circle maps on the triangles agree on the actual edge and vertex
fibres. Paste them to the realized mesh and retain the edge ramps. -/
theorem exists_circle_map_of_face_values [T2Space Y] (hside : FaceRamps R w G)
    (hcover : ∀ y : Y, ∃ q t, R.faceMap q t = y) :
    ∃ F : C(Y, UnitAddCircle), (∀ i, F (R.vertexPoint i) = 0) ∧
      ∀ a s, F (R.edgeMap a s) = edgeRamp (w a) s := by
  obtain ⟨F, hF⟩ := TorusSideHandleCompactPasting.exists_paste R.faceMap G hcover
    (fun q r s t he => face_values_agree R w G hside (x := ⟨q, s⟩) (y := ⟨r, t⟩) he)
  refine ⟨F, ?_, ?_⟩
  · intro i
    obtain ⟨q, t, ht⟩ := hcover (R.vertexPoint i)
    obtain ⟨r, j, he⟩ := vertex_of_face_point R (x := ⟨q, t⟩) ht
    have hv := congrArg (fun p : FacePoints f => facePoint R p) he
    change R.faceMap q t = R.faceMap r (StdSimplex.single j) at hv
    exact (congrArg F (ht.symm.trans hv)).trans
      ((hF r (StdSimplex.single j)).trans (face_value_at_corner R w G hside r j))
  · intro a s
    have hpos : 0 < (edgeSlots M.faceEdge a).card := by
      rw [M.slotCount]
      split <;> norm_num
    obtain ⟨⟨q, i⟩, hi⟩ := Finset.card_pos.mp hpos
    have he : M.faceEdge q i = a := (mem_edgeSlots _ _ _).mp hi
    let t := (R.edgeParameter q i).symm s
    have ht : R.faceMap q (StdSimplex.map (sideCorner i) t) = R.edgeMap a s := by
      rw [R.faceSide]
      change R.edgeMap (M.faceEdge q i) (R.edgeParameter q i ((R.edgeParameter q i).symm s)) = _
      rw [Homeomorph.apply_symm_apply, he]
    rw [← ht, hF q, hside q i]
    change edgeRamp (w (M.faceEdge q i)) (R.edgeParameter q i ((R.edgeParameter q i).symm s)) = _
    rw [Homeomorph.apply_symm_apply, he]

end Bolza.TorusSideHandleCirclePasting

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedSlotDevelopment
public import Bolza.TorusSideHandleClosedTriangleDevelopment
import all Bolza.TorusTwoHoledCutNativeFanCoverage
import Bolza.TorusSideHandleAffinePatchTrace
import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedSlotSeparation

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles ThinPartTriangleSquare
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutNativeFanCoverage
open TorusSideHandleAffineCompression TorusSideHandleAffinePatchTrace TorusSideHandleClosedCorners
open TorusSideHandleSlotDevelopment TorusSideHandleSlotTriangles TorusSideHandlePatchDisjoint
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

theorem patchCorner_nondegenerate (P : TrianglePatch X) :
    determinant (patchCorner P 0) (patchCorner P 1) (patchCorner P 2) ≠ 0 := by
  simpa only [patchCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using P.nondegenerate

theorem triangle_patchCorners (P : TrianglePatch X) :
    triangle (patchCorner P 0) (patchCorner P 1) (patchCorner P 2) = triangle P.x P.p P.q := by
  simp only [patchCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

theorem disjoint_patches_of_open_faces (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (hF : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hdis : Pairwise fun p q => Disjoint (G p '' positiveWeights) (G q '' positiveWeights)) :
    Pairwise fun p q => AEDisjoint (PaperSkeleton.Model.volume X) (P p).face (P q).face := by
  intro p q hpq
  exact ((pulled_disjoint (D := D) (k := k) (hdis hpq)).aedisjoint).congr
    (patchTrace_of_affine_compression (P p) (G p) (hF p))
    (patchTrace_of_affine_compression (P q) (G q) (hF q))

/-- Distinct developed slots have disjoint interiors. This argument
uses only the open face images and the native patches. -/
theorem disjoint_indexed_slot_interiors (P : Fin f → TrianglePatch X)
    (hdis : Pairwise fun p q => AEDisjoint (PaperSkeleton.Model.volume X) (P p).face (P q).face)
    {p q : Fin f × Fin 3} (hneq : p ≠ q) {E H : EdgeDomain ≃ₜ EdgeDomain} {x y : ℍ}
    (S : SlotDevelopment X E (patchCorner (P p.1)) p.2 x y)
    (T : SlotDevelopment X H (patchCorner (P q.1)) q.2 x y) :
    Disjoint (interior (triangle x y S.apex)) (interior (triangle x y T.apex)) := by
  obtain ⟨p, i⟩ := p
  obtain ⟨q, j⟩ := q
  rw [slot_interior_eq_developed S (P p) (patchCorner_nondegenerate (P p)) (triangle_patchCorners (P p)),
      slot_interior_eq_developed T (P q) (patchCorner_nondegenerate (P q)) (triangle_patchCorners (P q))]
  by_cases h : p = q
  · subst q
    exact disjoint_developedInteriors_of_ne (P p) (slot_motions_ne S T
      (patchCorner_nondegenerate (P p)) (fun hij => hneq (congrArg (fun l : Fin 3 => (p, l)) hij)))
  · exact disjoint_developedInteriors_of_aedisjoint (P p) (P q) S.motion T.motion (hdis h)

end Bolza.TorusSideHandleIndexedSlotSeparation

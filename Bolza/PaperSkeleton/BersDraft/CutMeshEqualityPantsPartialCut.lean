/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
public import Bolza.PaperSkeleton.BersDraft.CutMeshDualTree

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPartialCut

open Set Topology Function Convexity CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

abbrev Faces (faces : Finset (Fin f)) := {q : Fin f // q ∈ faces}
abbrev PartialPoints (faces : Finset (Fin f)) := Σ _ : Faces faces, FaceDomain

def forget {faces : Finset (Fin f)} (x : PartialPoints faces) : FacePoints f := ⟨x.1.val, x.2⟩

def partialIdentification (R : CellRealization K M) (faces : Finset (Fin f))
    (removed : Finset (Fin e)) (x y : PartialPoints faces) : Prop :=
  sideIdentification R removed (forget x) (forget y)

abbrev PartialCut (R : CellRealization K M) (faces : Finset (Fin f)) (removed : Finset (Fin e)) :=
  Quot (partialIdentification R faces removed)

def triangleIn (R : CellRealization K M) {faces : Finset (Fin f)} (removed : Finset (Fin e))
    (q : Faces faces) (x : FaceDomain) : PartialCut R faces removed :=
  Quot.mk _ ⟨q, x⟩

def sideParameter (R : CellRealization K M) (q : Fin f) (j : Fin 3) (t : EdgeDomain) :
    FaceDomain :=
  StdSimplex.map (sideCorner j) ((R.edgeParameter q j).symm t)

def partialSide (R : CellRealization K M) {faces : Finset (Fin f)} (removed : Finset (Fin e))
    (q : Faces faces) (j : Fin 3) (t : EdgeDomain) : PartialCut R faces removed :=
  triangleIn R removed q (sideParameter R q.val j t)

theorem triangleIn_continuous (R : CellRealization K M)
    {faces : Finset (Fin f)} (removed : Finset (Fin e)) (q : Faces faces) :
    Continuous (triangleIn R removed q) :=
  continuous_quot_mk.comp continuous_sigmaMk

theorem sideParameter_continuous (R : CellRealization K M) (q : Fin f) (j : Fin 3) :
    Continuous (sideParameter R q j) :=
  (StdSimplex.continuous_map (R := ℝ) (sideCorner j)).comp (R.edgeParameter q j).symm.continuous

theorem partialSide_continuous (R : CellRealization K M)
    {faces : Finset (Fin f)} (removed : Finset (Fin e)) (q : Faces faces) (j : Fin 3) :
    Continuous (partialSide R removed q j) :=
  (triangleIn_continuous R removed q).comp (sideParameter_continuous R q.val j)

theorem continuous_partialCut_iff (R : CellRealization K M) {faces : Finset (Fin f)}
    {removed : Finset (Fin e)} {Z : Type} [TopologicalSpace Z] (g : PartialCut R faces removed → Z) :
    Continuous g ↔ ∀ q : Faces faces, Continuous (g ∘ triangleIn R removed q) := by
  constructor
  · intro h q
    exact h.comp (triangleIn_continuous R removed q)
  · intro h
    have h' : Continuous (g ∘ Quot.mk (partialIdentification R faces removed)) :=
      continuous_sigma_iff.mpr h
    exact continuous_coinduced_dom.mpr h'

theorem partialSide_eq (R : CellRealization K M) {faces : Finset (Fin f)}
    {removed : Finset (Fin e)} {p q : Faces faces} {i j : Fin 3}
    (ha : M.faceEdge p.val i ∈ removed) (he : M.faceEdge p.val i = M.faceEdge q.val j)
    (t : EdgeDomain) : partialSide R removed p i t = partialSide R removed q j t :=
  Quot.sound ⟨(p.val, i), (q.val, j), t, ha, he, rfl, rfl⟩

/-- With one face and no sewn edges the partial quotient is that triangle. -/
def rootHomeomorph (R : CellRealization K M) (q : Fin f) : PartialCut R {q} ∅ ≃ₜ FaceDomain where
  toFun := Quot.lift (fun x : PartialPoints {q} => x.2) (by
    rintro _ _ ⟨_, _, _, ha, _, _, _⟩
    exact (Finset.notMem_empty _ ha).elim)
  invFun := triangleIn R ∅ ⟨q, Finset.mem_singleton_self q⟩
  left_inv := by
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨⟨r, hr⟩, x⟩
    obtain rfl := Finset.mem_singleton.mp hr
    rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr (fun _ => continuous_id))
  continuous_invFun := triangleIn_continuous R ∅ _

theorem rootHomeomorph_triangleIn (R : CellRealization K M) (q : Fin f)
    (r : Faces ({q} : Finset (Fin f))) (x : FaceDomain) :
    rootHomeomorph R q (triangleIn R ∅ r x) = x := rfl

/-- The final stage, indexed by all faces, agrees with the original tree cut. -/
def allFacesHomeomorph (R : CellRealization K M) (removed : Finset (Fin e)) :
    PartialCut R Finset.univ removed ≃ₜ TreeCut R removed where
  toFun := Quot.lift (fun x => Quot.mk _ (forget x)) (fun _ _ h => Quot.sound h)
  invFun := Quot.lift (fun x : FacePoints f =>
    triangleIn R removed ⟨x.1, Finset.mem_univ _⟩ x.2) (by
      rintro ⟨p, x⟩ ⟨q, y⟩ h
      exact Quot.sound h)
  left_inv := fun z => Quot.inductionOn z (fun ⟨⟨_, _⟩, _⟩ => rfl)
  right_inv := fun z => Quot.inductionOn z (fun ⟨_, _⟩ => rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma_iff.mpr (fun p => by
    change Continuous (fun x : FaceDomain =>
      Quot.mk (sideIdentification R removed) (⟨p.val, x⟩ : FacePoints f))
    exact continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : Fin f => FaceDomain) (i := p.val))))
  continuous_invFun := continuous_quot_lift _ (continuous_sigma_iff.mpr (fun r => by
    change Continuous (triangleIn R removed ⟨r, Finset.mem_univ r⟩)
    exact triangleIn_continuous R removed ⟨r, Finset.mem_univ r⟩))

theorem allFacesHomeomorph_side (R : CellRealization K M) (removed : Finset (Fin e))
    (p : Fin f × Fin 3) (t : EdgeDomain) :
    allFacesHomeomorph R removed
      (partialSide R removed ⟨p.1, Finset.mem_univ _⟩ p.2 t) = cutSide R removed p t := by
  change Quot.mk (sideIdentification R removed) (slotPoint R p t) = cutSide R removed p t
  rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPartialCut

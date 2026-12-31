/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutCore
public import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySignedEdgeCopies

open Set Topology Model Geodesics
open CutTopologyCuffCylinder CutTopologyTruncation CutTopologyCutCore
open ClosedGeodesicsLoops
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

theorem cuff_subset_tube (A : CuffCollars c) (i : Fin 3) :
    range (c i).path ⊆ A.tube i := by
  rw [← A.coreTrace i]
  rintro _ ⟨θ, rfl⟩
  exact (A.chart i (CutTopologyCuffCylinder.center, θ)).property

/-- Copy an actual point of the cuff to the chosen signed cut boundary,
keeping its angular collar coordinate. -/
def signedCuffPoint (A : CuffCollars c) (i : Fin 3) (b : Bool)
    (u : range (c i).path) : X.carrier :=
  boundaryMap A (i, b) ((A.chart i).symm ⟨u.val, cuff_subset_tube A i u.property⟩).2

theorem signedCuffPoint_continuous (A : CuffCollars c) (i : Fin 3) (b : Bool) :
    Continuous (signedCuffPoint A i b) := by
  let j (u : range (c i).path) : A.tube i := ⟨u.val, cuff_subset_tube A i u.property⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  have hθ : Continuous (fun u => ((A.chart i).symm (j u)).2) :=
    continuous_snd.comp ((A.chart i).symm.continuous.comp hj)
  exact (ambientChart_openEmbedding A i).continuous.comp (continuous_const.prodMk hθ)

/-- A lifted cuff edge has one map to each of the two signed copies in the
compact cut. The image depends only on its projection and the sign. -/
def signedEdgeCopy (A : CuffCollars c) (i : Fin 3) (b : Bool)
    {E : Set ℍ} (hE : MapsTo X.projection E (range (c i).path)) (u : E) : X.carrier :=
  signedCuffPoint A i b ⟨X.projection u.val, hE u.property⟩

theorem signedEdgeCopy_continuous (A : CuffCollars c) (i : Fin 3) (b : Bool)
    {E : Set ℍ} (hE : MapsTo X.projection E (range (c i).path)) :
    Continuous (signedEdgeCopy A i b hE) :=
  (signedCuffPoint_continuous A i b).comp
    (((projection_continuous X).comp continuous_subtypeVal).subtype_mk _)

theorem signedEdgeCopy_mem_boundary (A : CuffCollars c) (i : Fin 3) (b : Bool)
    {E : Set ℍ} (hE : MapsTo X.projection E (range (c i).path)) (u : E) :
    signedEdgeCopy A i b hE u ∈ boundary A (i, b) :=
  mem_range_self _

theorem signedEdgeCopy_mem_piece {A : CuffCollars c} (C : CutCore A) (i : Fin 3) (b : Bool)
    {E : Set ℍ} (hE : MapsTo X.projection E (range (c i).path)) (u : E) :
    signedEdgeCopy A i b hE u ∈ C.piece (C.incident (i, b)) :=
  C.boundary_subset_piece (i, b) (signedEdgeCopy_mem_boundary A i b hE u)

theorem signedEdgeCopy_eq_of_projection_eq (A : CuffCollars c) (i : Fin 3) (b : Bool)
    {E F : Set ℍ} (hE : MapsTo X.projection E (range (c i).path))
    (hF : MapsTo X.projection F (range (c i).path))
    (u : E) (v : F) (he : X.projection u.val = X.projection v.val) :
    signedEdgeCopy A i b hE u = signedEdgeCopy A i b hF v :=
  congrArg (signedCuffPoint A i b) (Subtype.ext he)

/-- Deck pairing gives the same physical boundary point when it preserves
the cuff label and the chosen sign. -/
theorem signedEdgeCopy_paired (A : CuffCollars c) (i : Fin 3) (b : Bool) (g : X.group)
    {E F : Set ℍ} (hE : MapsTo X.projection E (range (c i).path))
    (hF : MapsTo X.projection F (range (c i).path))
    (u : E) (hu : (g : ℍ ≃ᵢ ℍ).symm u.val ∈ F) :
    signedEdgeCopy A i b hE u = signedEdgeCopy A i b hF ⟨(g : ℍ ≃ᵢ ℍ).symm u.val, hu⟩ :=
  signedEdgeCopy_eq_of_projection_eq A i b hE hF _ _ (projection_invariant X g⁻¹ u.val).symm

theorem signedEdgeCopies_disjoint (A : CuffCollars c) {i j : Fin 3} {b d : Bool}
    (hn : (i, b) ≠ (j, d)) {E F : Set ℍ} (hE : MapsTo X.projection E (range (c i).path))
    (hF : MapsTo X.projection F (range (c j).path)) :
    Disjoint (range (signedEdgeCopy A i b hE)) (range (signedEdgeCopy A j d hF)) :=
  (boundary_pairwise_disjoint A hn).mono
    (by rintro _ ⟨u, rfl⟩; exact signedEdgeCopy_mem_boundary A i b hE u)
    (by rintro _ ⟨u, rfl⟩; exact signedEdgeCopy_mem_boundary A j d hF u)

end Bolza.PaperSkeleton.BersDraft.CutTopologySignedEdgeCopies

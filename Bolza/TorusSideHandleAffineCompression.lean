/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineFaceLift
public import Bolza.TorusSideHandleClosedCorners
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleAffineCompression

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous)
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates (positiveWeights_dense)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineFaceLift TorusSideHandleClosedReadout TorusSideHandleClosedCorners
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- Parametrize a native patch by the simplex with the patch's vertex order. -/
def patchParam (P : TrianglePatch X) : C(FaceDomain, ℍ) :=
  affineFaceLift P.x P.p P.q

theorem patchParam_single (P : TrianglePatch X) (i : Fin 3) :
    patchParam P (StdSimplex.single i) = patchCorner P i :=
  affineFaceLift_single P.x P.p P.q i

/-- The closed face map agrees with forward compression on positive weights. -/
def AffineFaceCompression (D : Core A) (k : Fin D.count) (P : TrianglePatch X)
    (G : C(FaceDomain, D.piece k)) : Prop :=
  ∀ (t : FaceDomain), t ∈ positiveWeights →
    ∃ hy : X.projection (patchParam P t) ∈ D.side k,
      (D.compress k ⟨X.projection (patchParam P t), hy⟩).val = (G t).val

theorem projection_patchParam_eq_inverse (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) (t : FaceDomain) (ht : t ∈ positiveWeights)
    (hi : (G t).val ∈ interior (D.piece k)) :
    X.projection (patchParam P t) = ((D.compress k).symm ⟨(G t).val, hi⟩).val := by
  obtain ⟨hy, he⟩ := h t ht
  have he' : D.compress k ⟨X.projection (patchParam P t), hy⟩ = ⟨(G t).val, hi⟩ :=
    Subtype.ext he
  rw [← he', Homeomorph.symm_apply_apply]

/-- The closed inverse and the native parametrization give the same
projection even on the boundary of the simplex. -/
theorem readout_eq_projection_patchParam (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (t : FaceDomain) :
    F (G t) = X.projection (patchParam P t) := by
  have he : (fun s => F (G s)) = fun s => X.projection (patchParam P s) := by
    apply Continuous.ext_on positiveWeights_dense (F.continuous.comp G.continuous)
      ((projection_continuous X).comp (patchParam P).continuous)
    intro s hs
    obtain ⟨hy, hs'⟩ := h s hs
    have hi : (G s).val ∈ interior (D.piece k) := by
      rw [← hs']
      exact (D.compress k ⟨X.projection (patchParam P s), hy⟩).property
    exact (hF ⟨(G s).val, hi⟩).trans (projection_patchParam_eq_inverse P G h s hs hi).symm
  exact congrFun he t

theorem readout_single_eq_projection_corner (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (i : Fin 3) :
    F (G (StdSimplex.single i)) = X.projection (patchCorner P i) := by
  rw [readout_eq_projection_patchParam P G h F hF, patchParam_single]

end Bolza.TorusSideHandleAffineCompression

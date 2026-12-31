/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineCompression
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
import all Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedAffineFibres

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartNativeHalfspaces (coordinates_injective)
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineCompression TorusSideHandleAffineFaceLift TorusSideHandleClosedReadout

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

theorem patchParam_eq_nativeSimplexChart (P : TrianglePatch X) (t : FaceDomain) :
    patchParam P t = (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val := by
  apply coordinates_injective
  exact (affineFaceLift_coordinates P.x P.p P.q t).trans
    (nativeSimplexChart_coordinates P.x P.p P.q P.nondegenerate t).symm

/-- A closed face on the compatible core is injective even at its
corners. Its projection is read in the injective branch of its patch. -/
theorem closed_faceMap_injective (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : AffineFaceCompression D k P G) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) : Function.Injective G := by
  intro u v he
  have hp : X.projection (patchParam P u) = X.projection (patchParam P v) :=
    (readout_eq_projection_patchParam P G h F hF u).symm.trans
      ((congrArg (fun z : D.piece k => F z) he).trans (readout_eq_projection_patchParam P G h F hF v))
  let E := nativeSimplexChart P.x P.p P.q P.nondegenerate
  have hp' : X.projection (E u).val = X.projection (E v).val := by
    simpa only [patchParam_eq_nativeSimplexChart] using hp
  exact E.injective (Subtype.ext (patch_injective X P.center
    (P.inBranch (E u).property) (P.inBranch (E v).property) hp'))

end Bolza.TorusSideHandleClosedAffineFibres

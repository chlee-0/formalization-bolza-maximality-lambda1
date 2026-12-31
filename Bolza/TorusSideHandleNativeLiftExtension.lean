/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleNativeOpenLift
public import Bolza.TorusSideHandleOpenFaceTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleNativeLiftExtension

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleNativeOpenLift TorusSideHandleOpenFaceTrace
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

/-- Extending the branch lift from its open domain to the closed
simplex supplies the pointwise trace used in the attaching argument. -/
theorem openFaceTrace_of_extension (T : RealizedPiece D k) (L : Fin T.f → C(FaceDomain, ℍ))
    (hL : ∀ (q : Fin T.f) (t : (positiveWeights : Set FaceDomain)), L q t.val = openSimplexLift T q t) :
    OpenFaceTrace T L := by
  intro q t ht hi
  let u : (positiveWeights : Set FaceDomain) := ⟨t, ht⟩
  exact (congrArg X.projection (hL q u)).trans (projection_openSimplexLift T q u)

end Bolza.TorusSideHandleNativeLiftExtension

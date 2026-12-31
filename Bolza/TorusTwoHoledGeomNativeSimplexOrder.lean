/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
public import Bolza.TorusSideHandleAffineCompression
import Bolza.ThinPartNativeHalfspaces

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomNativeSimplexOrder

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartNativeHalfspaces (coordinates_injective)
open ThinPartTriangleSquare (determinant)
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineFaceLift TorusSideHandleAffineCompression
open scoped UpperHalfPlane

/-- The chart used to compress the clipped leaf has the same ordered
barycentric parametrization as the native face lift. -/
theorem nativeSimplexChart_eq_affineFaceLift (x y z : ℍ) (h : determinant x y z ≠ 0)
    (t : FaceDomain) :
    (nativeSimplexChart x y z h t).val = affineFaceLift x y z t := by
  apply coordinates_injective
  rw [nativeSimplexChart_coordinates, affineFaceLift_coordinates]

/-- Keep the pointwise compression formula of the native chart when the
closed leaf becomes a face of the indexed fan. -/
theorem affineFaceCompression_of_native_chart
    {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
    {D : Core A} {k : Fin D.count} (P : TrianglePatch X) (G : C(FaceDomain, D.piece k))
    (h : ∀ t ∈ (positiveWeights : Set FaceDomain),
      ∃ hy : X.projection (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val ∈ D.side k,
        (G t).val =
          (D.compress k ⟨X.projection (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val, hy⟩).val) :
    AffineFaceCompression D k P G := by
  intro t ht
  obtain ⟨hy, he⟩ := h t ht
  have hparam :
      (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val = patchParam P t :=
    nativeSimplexChart_eq_affineFaceLift P.x P.p P.q P.nondegenerate t
  have hy' : X.projection (patchParam P t) ∈ D.side k := hparam ▸ hy
  have hp :
      (⟨X.projection (nativeSimplexChart P.x P.p P.q P.nondegenerate t).val, hy⟩ : D.side k) =
        ⟨X.projection (patchParam P t), hy'⟩ :=
    Subtype.ext (congrArg X.projection hparam)
  exact ⟨hy', (congrArg (fun x : D.side k => (D.compress k x).val) hp).symm.trans he.symm⟩

end Bolza.TorusTwoHoledGeomNativeSimplexOrder

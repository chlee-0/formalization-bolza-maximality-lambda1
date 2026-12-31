/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaces
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristic
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexDisk
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCharacteristic

open Set Topology Convexity Model Geodesics
open CutMeshCellRealization CutMeshPolygonMarks CutMeshExistRefinedFaces
open CutMeshExistNativeSimplex CutMeshExistCharacteristic CutMeshExistSimplexDisk
open CutMeshEqualityPantsNativeRefinement CutMeshTriangleBoundary
open ThinPartFanMeasure
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

def refinedSimplexChart (s : RefinedFace P k n) : FaceDomain ≃ₜ s.2.val.region :=
  nativeSimplexChart s.2.val.x s.2.val.y s.2.val.z (refinedFace_det_ne s)

def refinedSimplexMap (s : RefinedFace P k n) : C(FaceDomain, P.core.piece k) :=
  ⟨refinedFaceMap s ∘ refinedSimplexChart s,
    (refinedFaceMap s).continuous.comp (refinedSimplexChart s).continuous⟩

theorem refinedSimplexChart_open (s : RefinedFace P k n) (t : FaceDomain) :
    refinedSimplexChart s t ∈ refinedOpen s ↔ t ∈ positiveWeights :=
  nativeSimplexChart_interior _ _ _ (refinedFace_det_ne s) t

theorem refinedSimplexMap_open_image (s : RefinedFace P k n) :
    refinedSimplexMap s '' positiveWeights = refinedFaceMap s '' refinedOpen s := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨refinedSimplexChart s t, (refinedSimplexChart_open s t).mpr ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := (refinedSimplexChart s).surjective u
    exact ⟨t, (refinedSimplexChart_open s t).mp hu, rfl⟩

theorem refinedSimplexMap_range (s : RefinedFace P k n) :
    range (refinedSimplexMap s) = range (refinedFaceMap s) := by
  change range (refinedFaceMap s ∘ refinedSimplexChart s) = _
  rw [range_comp, (refinedSimplexChart s).surjective.range_eq, image_univ]

theorem refinedSimplexChart_corner (s : RefinedFace P k n) (i : Fin 3) :
    (refinedSimplexChart s (StdSimplex.single i)).val =
      (![s.2.val.x, s.2.val.y, s.2.val.z] : Fin 3 → ℍ) i :=
  nativeSimplexChart_corner _ _ _ (refinedFace_det_ne s) i

theorem refinedSimplexMap_rim_image (s : RefinedFace P k n) :
    refinedSimplexMap s '' positiveWeightsᶜ =
      refinedFaceMap s '' (Subtype.val ⁻¹'
        (spoke s.2.val.x s.2.val.y ∪ (spoke s.2.val.y s.2.val.z ∪ spoke s.2.val.x s.2.val.z))) := by
  have hrim : (refinedOpen s)ᶜ =
      (Subtype.val ⁻¹'
        (spoke s.2.val.x s.2.val.y ∪ (spoke s.2.val.y s.2.val.z ∪ spoke s.2.val.x s.2.val.z))) := by
    rw [← triangle_sdiff_interior_eq_spokes _ _ _ (refinedFace_det_ne s)]
    ext u
    change (u.val ∉ interior s.2.val.region) ↔
      u.val ∈ s.2.val.region ∧ u.val ∉ interior s.2.val.region
    exact ⟨fun h => ⟨u.property, h⟩, And.right⟩
  rw [← hrim]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨refinedSimplexChart s t, fun hu => ht ((refinedSimplexChart_open s t).mp hu), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := (refinedSimplexChart s).surjective u
    exact ⟨t, fun ht => hu ((refinedSimplexChart_open s t).mpr ht), rfl⟩

/-- Realize the 2-cell characteristic map on the actual compact piece. -/
theorem exists_refinedFaceCharacteristic (s : RefinedFace P k n) :
    Nonempty (Characteristic 2 (refinedSimplexMap s '' positiveWeights)
      (range (refinedSimplexMap s)) (refinedSimplexMap s '' positiveWeightsᶜ)) := by
  obtain ⟨E, hE⟩ := exists_simplexDisk
  refine exists_characteristic E positiveWeights hE (refinedSimplexMap s)
    (refinedSimplexMap s).continuous ?_
  intro t ht u he
  apply (refinedSimplexChart s).injective
  exact refinedFace_open_fiber s ((refinedSimplexChart_open s t).mpr ht) _ he

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCharacteristic

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartTriangleAngles
import Bolza.PaperSkeleton.BersDraft.PieceAreaNative
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

open Set Topology MeasureTheory Model
open ThinPartAmbientCharts ThinPartFanTriangles ThinPartTriangleSquare ThinPartTriangleDirections
open PieceAreaNative (projection_patch_measurePreserving)
open ClosedGeodesicsLoops (projection_continuous)
open scoped UpperHalfPlane BigOperators

/-- A nondegenerate triangle contained in an injective native chart upstairs. -/
structure TrianglePatch (X : Surface) where
  center : ℍ
  x : ℍ
  p : ℍ
  q : ℍ
  nondegenerate : determinant x p q ≠ 0
  inBranch : triangle x p q ⊆ (branch X.group X.disjoint center).target

variable {X : Surface}

def TrianglePatch.face (T : TrianglePatch X) : Set X.carrier :=
  X.projection '' triangle T.x T.p T.q

def TrianglePatch.angle (T : TrianglePatch X) : Fin 3 → ℝ :=
  ![corner T.x T.p T.q, corner T.p T.q T.x, corner T.q T.x T.p]

theorem TrianglePatch.measurable_face (T : TrianglePatch X) : MeasurableSet T.face :=
  ((triangle_compact T.x T.p T.q).image (projection_continuous X)).measurableSet

private theorem patch_injective (X : Surface) (z : ℍ) :
    InjOn X.projection (branch X.group X.disjoint z).target := by
  have hi := (branch X.group X.disjoint z).symm.injOn
  change InjOn (branch X.group X.disjoint z).symm (branch X.group X.disjoint z).target at hi
  rw [branch_symm] at hi
  intro u hu v hv h
  apply hi hu hv
  apply X.quotient.injective
  simpa only [X.projection_eq] using h

/-- Projection of the face through its native branch preserves its area. -/
theorem TrianglePatch.area_eq_defect (T : TrianglePatch X) :
    (Model.volume X).real T.face = Real.pi - ∑ i, T.angle i := by
  let U := (branch X.group X.disjoint T.center).target
  have hU : IsOpen U := (branch X.group X.disjoint T.center).open_target
  have hproj := projection_patch_measurePreserving X T.center hU
    (Subset.rfl : U ⊆ (branch X.group X.disjoint T.center).target)
  have htri := ThinPartCollarVolume.restrict_injective_image X.projection
    (MeasureTheory.volume : Measure ℍ) (Model.volume X) U (triangle T.x T.p T.q) (X.projection '' U)
    hproj.measurable (patch_injective X T.center) rfl hproj T.inBranch T.measurable_face
  have hμ := congrArg (fun μ : Measure X.carrier => μ univ) htri.map_eq
  simp only [Measure.map_apply htri.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] at hμ
  change (Model.volume X (X.projection '' triangle T.x T.p T.q)).toReal = _
  rw [← hμ, ThinPartTriangleAngles.triangle_angle_area_unoriented _ _ _ T.nondegenerate]
  simp [Fin.sum_univ_three, TrianglePatch.angle]

end Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

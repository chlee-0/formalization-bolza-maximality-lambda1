/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.HerschBase

open MeasureTheory
open PaperSkeleton.Model (Surface)
open ThinPartEmbeddedCollar (Ambient)

abbrev AmbientSpace := EuclideanSpace ℝ (Fin 3)

abbrev UnitSphere := ↥(Metric.sphere (0 : AmbientSpace) 1)

/-- The scalar component in the standard Euclidean coordinates. -/
def coordinate (i : Fin 3) (p : UnitSphere) : ℝ :=
  EuclideanSpace.proj i (p : AmbientSpace)

/-- The volume of the installed hyperbolic metric is finite. -/
theorem finite_volume (X : Surface) : IsFiniteMeasure (Model.volume X) := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  constructor
  unfold Model.volume
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback,
    ThinPartSourceVolume.total_volume X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback]
  exact measure_lt_top _ _

end Bolza.PaperSkeleton.YangYau.HerschBase

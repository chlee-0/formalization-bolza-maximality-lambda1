/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

open Model ThinPartFermi ThinPartIsometryAnalytic ThinPartAmbientLengthMetric
open scoped Manifold

/-- The quotient homeomorphism in the surface model preserves its physical distance. -/
theorem quotient_isometry (X : Surface) :
    letI := emetric X.group X.disjoint (groups_analytic X.group)
    letI := intrinsicPseudoMetric X
    Isometry X.quotient := by
  letI : PseudoEMetricSpace X.carrier := intrinsicPseudoMetric X
  letI : IsRiemannianManifold 𝓘(ℝ, Plane) X.carrier := ⟨fun _ _ => rfl⟩
  exact ThinPartSmoothSource.source_isometry X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback

end Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

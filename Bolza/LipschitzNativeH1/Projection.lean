/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric
public import Bolza.ThinPartAmbientSmoothScalar

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.LipschitzNativeH1.Projection

open PaperSkeleton.Model
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientDivergence
open ThinPartAmbientLengthMetric ThinPartIsometryAnalytic
open scoped NNReal UpperHalfPlane

/-- Pullback by the actual half-plane projection preserves the Lipschitz bound. -/
theorem pullback_lipschitz {X : Surface} {K : ℝ≥0} {F : X.carrier → ℝ}
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) :
    LipschitzWith K (F ∘ X.projection) := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  have hq : Isometry X.quotient := PaperSkeleton.SystoleGeodesic.SurfaceMetric.quotient_isometry X
  have hp : LipschitzWith 1 X.projection := by
    intro z w
    rw [← X.projection_eq z, ← X.projection_eq w, hq.edist_eq]
    exact projection_lipschitz X.group X.disjoint (groups_analytic X.group) z w
  simpa only [mul_one] using hF.comp hp

/-- The Fermi pullback used by the native chart tests is the pullback of the
surface function by the supplied half-plane projection. -/
theorem fermi_pullback {X : Surface} (F : X.carrier → ℝ) :
    (F ∘ X.quotient) ∘ projection X.group = (F ∘ X.projection) ∘ lift 1 := by
  funext p
  exact congrArg F (X.projection_eq (lift 1 p))

/-- The descended derivative in the native quotient frame. -/
def nativeGradient {X : Surface} (F : X.carrier → ℝ) : Ambient X.group → Plane :=
  ThinPartAmbientSmoothScalar.smoothGradient X.group X.disjoint (F ∘ X.quotient)

end Bolza.LipschitzNativeH1.Projection

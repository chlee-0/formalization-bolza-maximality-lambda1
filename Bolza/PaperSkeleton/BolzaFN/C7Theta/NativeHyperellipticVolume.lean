/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Octagon
import Bolza.ThinPartSourceLiftSymmetry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.NativeHyperellipticVolume

open MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open Octagon (align project project_rotation_four projection_align)
open GlobalReciprocal (hyperelliptic)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private def involutionHomeomorph : GluedCurve.Space ≃ₜ GluedCurve.Space where
  toFun := hyperelliptic
  invFun := hyperelliptic
  left_inv := HyperellipticQuotient.involution
  right_inv := HyperellipticQuotient.involution
  continuous_toFun := hyperelliptic.continuous
  continuous_invFun := hyperelliptic.continuous

/-- The arithmetic half-turn lifts the actual involution through the fixed
witness's cover. Hence the involution preserves its native metric volume. -/
theorem measurePreserving_hyperelliptic :
    MeasurePreserving hyperelliptic
      (Model.volume (surface bolzaWitness)) (Model.volume (surface bolzaWitness)) := by
  let X := surface bolzaWitness
  letI : RiemannianBundle (fun p : GluedCurve.Space =>
      TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) := X.metric
  let J : ℍ ≃ᵢ ℍ := align * R2EOctagonBelyiSide.Action.rotation ^ 4 * align⁻¹
  have hl (z : ℍ) : involutionHomeomorph (X.projection z) = X.projection (J z) := by
    have hz : X.projection z = project (align⁻¹ z) := by
      simpa only [IsometryEquiv.apply_inv_self] using projection_align (align⁻¹ z)
    change hyperelliptic (X.projection z) = X.projection (J z)
    let w := (R2EOctagonBelyiSide.Action.rotation ^ 4) (align⁻¹ z)
    have hJ : J z = align w := by simp only [J, w, IsometryEquiv.mul_apply]
    exact (congrArg (fun p : GluedCurve.Space => hyperelliptic p) hz).trans
      ((project_rotation_four (align⁻¹ z)).symm.trans
        ((projection_align w).symm.trans (congrArg X.projection hJ.symm)))
  exact ThinPartSourceLiftSymmetry.measurePreserving X.projection X.localDiffeo
    (Model.projection_surjective X) involutionHomeomorph J hl X.pullback
    (T3NativeWPCover.covering bolzaWitness.geometry)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.NativeHyperellipticVolume

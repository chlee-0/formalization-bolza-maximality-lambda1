/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.BolzaTriangleGeometry
import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-! The covolume is the native measure of the doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldIdentityMeasure

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open BolzaTriangleGeometry (orientedFundamentalPolygon oriented_fundamental_domain oriented_covolume
  angle_eight angle_three angle_two)
open BolzaTriangleGeometryMirrors (polygon)
open TauCeti.UpperHalfPlane (ConvexPolygon)

private theorem projective_countable : Countable polygon.triangleGroup := by
  letI := (ConvexPolygon.isCofinite_triangleGroup angle_eight angle_three angle_two).discreteTopology
  infer_instance

private theorem projective_measurePreserving (g : polygon.triangleGroup) :
    MeasurePreserving (fun w : ℍ => g • w) volume volume :=
  measurePreserving_smul (g : PSL(2, ℝ)) (volume : Measure ℍ)

private theorem projective_invariant :
    SMulInvariantMeasure polygon.triangleGroup ℍ volume := by
  constructor
  intro g s hs
  have hg := projective_measurePreserving g
  rw [← Measure.map_apply hg.measurable hs, hg.map_eq]

theorem polygon_volume :
    (volume : Measure ℍ) orientedFundamentalPolygon = ENNReal.ofReal (Real.pi / 12) := by
  letI : Countable polygon.triangleGroup := projective_countable
  letI : MeasurableConstSMul polygon.triangleGroup ℍ :=
    ⟨fun g => (projective_measurePreserving g).measurable⟩
  letI : SMulInvariantMeasure polygon.triangleGroup ℍ volume := projective_invariant
  exact (oriented_fundamental_domain.covolume_eq_volume volume).symm.trans oriented_covolume

end Bolza.SpectralTrace.SigmaEllipticUnfoldIdentityMeasure

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonAxisDescent
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitC7
import Bolza.PaperSkeleton.IsometricLiftMetric
import Bolza.PaperSkeleton.KYGlobal.MarkedWitness
import Bolza.PaperSkeleton.ThetaChart.PositiveBall
import Bolza.PaperSkeleton.ThetaChart.MarkingReplacement
import Bolza.ThinPartNativeClassification

/-! Orient the native source lift used by the chart criterion at the fixed Bolza double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartSource

open Model Reference
open KYGlobal.MarkedWitness (witness)
open Theta (twist)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open ThetaFamily.Reflection (conjugation conjugation_involutive)
open ThinPartUniformizingAction (nativeSL2)
open ThetaChart.MarkingReplacement (Fibres)
open scoped UpperHalfPlane MatrixGroups

/-- The isometry from the marked surface to the fixed Bolza double can be
lifted by an orientation-preserving half-plane motion. -/
theorem exists_source_motion :
    let X := surface witness
    let Y := (closedDoubleFamily BolzaFN.lengths (twist BolzaFN.point)).val
    ∃ (a : SL(2, ℝ)) (e : X.carrier ≃ₜ Y.carrier),
      @Isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) e ∧
        ∀ z : ℍ, Y.projection (nativeSL2 a z) = e (X.projection z) := by
  let X := surface witness
  let Y := (closedDoubleFamily BolzaFN.lengths (twist BolzaFN.point)).val
  have h : Isometric X Y := (BolzaFN.C7Theta.SlitC7.c7_for_witness witness).symm
  obtain ⟨F⟩ := h
  let e : X.carrier ≃ₜ Y.carrier := @IsometryEquiv.toHomeomorph X.carrier Y.carrier
    (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F
  have he : @Isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) e :=
    @IsometryEquiv.isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F
  obtain ⟨b, hb⟩ := projection_surjective Y (e (X.projection UpperHalfPlane.I))
  obtain ⟨L, _, hL, hLi⟩ := IsometricLift.exists_liftHomeomorph X Y e UpperHalfPlane.I b hb.symm
  let g : ℍ ≃ᵢ ℍ := { L.toEquiv with
    isometry_toFun := IsometricLiftMetric.lift_isometry X Y e he L hL hLi }
  have hg (z : ℍ) : Y.projection (g z) = e (X.projection z) := hL z
  obtain ⟨a, ha | ha⟩ := ThinPartNativeClassification.classification g
  · exact ⟨a, e, he, fun z => (congrArg Y.projection (ha z)).symm.trans (hg z)⟩
  · have hGroup : X.group = R2EOctagonBelyiSide.Action.octagonGroup :=
      R2FMetricTransport.geometry_group_eq SpectralTrace.SigmaLiftBase.markedComparison
    obtain ⟨σ, hIso, hσ⟩ := ThetaChart.PositiveBall.exists_reflection X (fun γ hγ => by
      rw [hGroup] at hγ ⊢
      exact KYBall.OctagonAxisDescent.conjugation_preserves_octagon hγ)
    refine ⟨a, σ.trans e, fun z w => (he (σ z) (σ w)).trans (hIso z w), ?_⟩
    intro z
    have hReflect : ThinPartNativeClassification.reflect (conjugation z) = z :=
      conjugation_involutive z
    have ha' : g (conjugation z) = nativeSL2 a z :=
      (ha (conjugation z)).trans (congrArg (nativeSL2 a) hReflect)
    calc
      Y.projection (nativeSL2 a z) = Y.projection (g (conjugation z)) :=
        congrArg Y.projection ha'.symm
      _ = e (X.projection (conjugation z)) := hg (conjugation z)
      _ = (σ.trans e) (X.projection z) := congrArg e (hσ z).symm

/-- Precomposition by a motion lifting the source comparison transports
the fibres of the particular lift used for the energy estimate. -/
theorem fibres_precompose_source_motion {X Y Z : Surface} (a : SL(2, ℝ))
    (e : X.carrier ≃ₜ Y.carrier)
    (he : ∀ z : ℍ, Y.projection (nativeSL2 a z) = e (X.projection z))
    {U : ℍ ≃ₜ ℍ} (hU : Fibres Y Z U) :
    Fibres X Z ((nativeSL2 a).toHomeomorph.trans U) := by
  intro z w
  change Z.projection (U (nativeSL2 a z)) = Z.projection (U (nativeSL2 a w)) ↔ _
  refine (hU (nativeSL2 a z) (nativeSL2 a w)).trans ?_
  rw [he z, he w]
  exact e.injective.eq_iff

end Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartSource

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartSource.exists_source_motion
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070MarkedChartSource.fibres_precompose_source_motion

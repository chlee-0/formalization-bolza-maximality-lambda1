/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.PaperSkeleton.Constants
public import Bolza.BolzaSpectralInputDefs
public import Bolza.BolzaCoverUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Reference
open Model Constants GluedCurve MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold MatrixGroups

/-- A witness of R2 on the fixed Bolza curve. -/
structure BolzaWitness where
  geometry : WPNativeBolzaEvaluation.Geometry
  included : geometry.group ≤
    ThinPartUniformizingAction.nativeGroup BolzaQuaternionOrder.lambdaB

theorem BolzaWitness.r2 (B : BolzaWitness) : BolzaCoverUniqueness.R2 :=
  ⟨B.geometry, B.included⟩

theorem BolzaWitness.systoleInput (B : BolzaWitness) : WPNativeBolzaEvaluation.S_B :=
  BolzaCoverUniqueness.S_B_of_R2 B.r2

def BolzaWitness.cover (B : BolzaWitness) :
    ThinPartAmbientL2.Cover B.geometry.group B.geometry.disjoint :=
  ThinPartAmbientL2.canonicalCover B.geometry.group B.geometry.disjoint

def surface (B : BolzaWitness) : Surface where
  carrier := Space
  baseMetric := LocalMaximalityCurveModelVolume.baseMetric
  charts := T3AxialBaseline.sourceCharts
  analytic := T3AxialBaseline.sourceManifold
  compact := CurveTopology.compact_space
  measurable := inferInstance
  borelSpace := inferInstance
  metric := LocalMaximalityModelMetric.bundle (gC := B.geometry.metric)
  group := B.geometry.group
  disjoint := B.geometry.disjoint
  projection := B.geometry.projection
  quotient := B.geometry.quotient
  projection_eq := B.geometry.projection_eq
  localDiffeo := B.geometry.localDiffeo
  pullback := LocalMaximalityCurveDensityRegularity.cover_isometry
    B.geometry.metric B.geometry.projection B.geometry.localDiffeo B.geometry.pullback
  orientation g := by
    obtain ⟨a, _, ha⟩ := B.included g.property
    exact ⟨a, ha⟩

theorem lambda_eq (B : BolzaWitness) :
    lambda1 (surface B) = BolzaSpectralInput.lambdaB B.geometry B.cover :=
  BolzaSpectralInput.intrinsic_eq B.geometry B.cover

/-- Full first triplet and multiplicity-counted fourth-value bounds.
The accepted enclosure gives the sharper upper bound on the whole triplet. -/
def BolzaGap (B : BolzaWitness) : Prop :=
  Module.finrank ℝ (BolzaSpectralInput.eigenspace B.geometry B.cover) = 3 ∧
  lambda1 (surface B) ≤ 383935 / 100000 ∧
  (531887 / 100000 : ℝ) < BolzaSpectralInput.fourthValue B.geometry B.cover

end Bolza.PaperSkeleton.Reference

#print axioms Bolza.PaperSkeleton.Reference.surface
#print axioms Bolza.PaperSkeleton.Reference.lambda_eq
#print axioms Bolza.PaperSkeleton.Reference.BolzaGap

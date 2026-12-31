/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.HarmonicModel
public import Bolza.WPNativeLInfinityProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.Native

open GluedCurve MeasureTheory Reference WPNativeBolzaEvaluation
open scoped ENNReal
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
  WPNativeBeltramiComplex.complexModule

/-- The area measure of the same hyperbolic metric as the harmonic WP norm. -/
abbrev area (B : BolzaWitness) : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume B.geometry.metric B.geometry.group
    B.geometry.disjoint B.geometry.quotient

abbrev Coefficient (B : BolzaWitness) := Lp ℂ ∞ (area B)

abbrev Field (B : BolzaWitness) := WPNativeBeltramiComplex.fields B.geometry.rho

theorem wpNorm_zero (B : BolzaWitness) : HarmonicModel.wpNorm B (0 : Field B) = 0 := by
  letI harmonicNorm := normedGroup B.systoleInput B.geometry
  exact (norm_zero : ‖(0 : Field B)‖ = 0)

def mass (B : BolzaWitness) (μ : Coefficient B) : ℝ :=
  LocalMaximalityWPNorm.wpNorm (area B) (μ : Space → ℂ)

theorem mass_nonneg (B : BolzaWitness) (μ : Coefficient B) : 0 ≤ mass B μ := by
  unfold mass LocalMaximalityWPNorm.wpNorm
  exact Real.sqrt_nonneg _

def weightedMass (B : BolzaWitness) (μ : Coefficient B) (ρ : ℝ) : ℝ :=
  LocalMaximalityWPNorm.weightedNorm (area B) (μ : Space → ℂ) ρ

theorem weightedMass_nonneg (B : BolzaWitness) (μ : Coefficient B) (ρ : ℝ) :
    0 ≤ weightedMass B μ ρ := by
  unfold weightedMass LocalMaximalityWPNorm.weightedNorm
  exact Real.sqrt_nonneg _

theorem finiteArea (B : BolzaWitness) : IsFiniteMeasure (area B) :=
  LocalMaximalityWPNorm.native_finite B.geometry.metric B.geometry.group B.geometry.disjoint
    B.geometry.projection B.geometry.quotient B.geometry.projection_eq
    B.geometry.localDiffeo B.geometry.pullback

def projection (B : BolzaWitness) :
    letI := normedGroup B.systoleInput B.geometry
    letI := normedSpace B.systoleInput B.geometry
    Coefficient B →L[ℂ] Field B :=
  WPNativeLInfinityProjection.projection MeasurableFrame.canonicalCover B.geometry.rho
    B.geometry.compatible B.geometry.positive B.geometry.measurable B.geometry.metric
    B.geometry.assembled B.geometry.group B.geometry.disjoint B.geometry.analytic
    B.geometry.projection B.geometry.quotient B.geometry.projection_eq
    B.geometry.localDiffeo B.geometry.pullback systole systole_pos
    (c1_systole_lower B.systoleInput B.geometry)

/-- Orthogonal projection of the comparison coefficient contracts its native L² norm. -/
theorem projection_bound (B : BolzaWitness) (μ : Coefficient B) :
    HarmonicModel.wpNorm B (projection B μ) ≤ mass B μ := by
  have h := WPNativeLInfinityProjection.projection_bound MeasurableFrame.canonicalCover
    B.geometry.rho B.geometry.compatible B.geometry.positive B.geometry.measurable
    B.geometry.metric B.geometry.assembled B.geometry.group B.geometry.disjoint
    B.geometry.analytic B.geometry.projection B.geometry.quotient B.geometry.projection_eq
    B.geometry.localDiffeo B.geometry.pullback systole systole_pos
    (c1_systole_lower B.systoleInput B.geometry) μ
  rw [WPNativeLInfinityProjection.selected_recovery] at h
  exact h

end Bolza.PaperSkeleton.ThetaChart.Native

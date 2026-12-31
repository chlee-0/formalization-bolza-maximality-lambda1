/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BersCellMeasure
import Bolza.PaperSkeleton.ThetaChart.QCNativeCoefficient

/-! The native WP norm equals the L² norm of the cover coefficient
on one Dirichlet cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IntegratedChart.NativeCellNorm

open GluedCurve MeasureTheory ThinPartEmbeddedCollar WPNativeBolzaEvaluation
open ThinPartNativeDirichlet (cell)
open scoped UpperHalfPlane

/-- The cell integral uses hyperbolic area on the upper half-plane and
the native metric volume on the marked quotient. -/
theorem norm_sq_eq_cell_integral (G : Geometry) (hS : S_B)
    (o : ℍ) (F : WPNativeBeltramiComplex.fields G.rho) :
    letI := normedGroup hS G
    ‖F‖ ^ 2 = ∫ z in cell G.group o, ‖ThetaChart.QCNativeCoefficient.coverCoefficient G hS F z‖ ^ 2 := by
  letI := normedGroup hS G
  let ν : Measure ℍ := volume.restrict (cell G.group o)
  let μ : Measure Space := LocalMaximalityCurveModelVolume.realAtlasVolume G.metric
  let n : Space → ℝ := WPNativeBeltramiField.pointNormSq F.val G.metric
  have hmap : Measure.map G.projection ν = μ :=
    (BersCellMeasure.source_cell_measure G o).trans (native_area G)
  have hproj : Measurable G.projection := by
    have h : (G.quotient : Ambient G.group → Space) ∘ ambientProjection G.group = G.projection :=
      funext G.projection_eq
    rw [← h]
    exact (G.quotient.continuous.comp (ambientProjection_continuous G.group)).measurable
  have hn (p : Space) : n p = WPNativeBeltramiField.pointNorm F.val G.metric p ^ 2 := by
    change n p = (Real.sqrt (n p)) ^ 2
    rw [Real.sq_sqrt]
    rw [show n p = ‖BeltramiEnergy.selected MeasurableFrame.canonicalCover
        (WPNativeBeltramiField.coefficients F.val) p‖ ^ 2 from
      WPNativeBeltramiField.pointNormSq_eq F.val F.property.1 MeasurableFrame.canonicalCover
        G.rho G.compatible G.metric G.assembled p]
    positivity
  have hintegrable : Integrable n μ := by
    rw [show μ = LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint
      G.quotient from (native_area G).symm]
    exact WPNativeBeltramiField.native_square_integrable F.val F.property.1
      MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.measurable F.property.2
      G.metric G.assembled G.group G.disjoint G.analytic G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback systole systole_pos (c1_systole_lower hS G)
  calc
    ‖F‖ ^ 2 = ∫ p, n p ∂μ := by
      rw [native_norm hS G F]
      change (Real.sqrt (∫ p, n p ∂μ)) ^ 2 = _
      exact Real.sq_sqrt (integral_nonneg fun p => by rw [hn]; exact sq_nonneg _)
    _ = ∫ z, n (G.projection z) ∂ν := by
      rw [← hmap]
      exact integral_map hproj.aemeasurable (hmap.symm ▸ hintegrable.aestronglyMeasurable)
    _ = _ := integral_congr_ae (.of_forall fun z =>
      (hn (G.projection z)).trans
        (congrArg (fun r : ℝ => r ^ 2)
          (ThetaChart.QCNativeCoefficient.coverCoefficient_norm G hS F z)).symm)

end Bolza.PaperSkeleton.IntegratedChart.NativeCellNorm

#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeCellNorm.norm_sq_eq_cell_integral

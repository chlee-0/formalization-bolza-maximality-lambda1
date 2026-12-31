/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BersCellMeasure
import Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonCellVolume
import Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonTileVolume
import Bolza.SpectralTrace.EigenRegularityNative
import Bolza.SpectralTrace.SigmaLiftBase

/-! The marked arithmetic cell has area `4π`. Cover uniqueness transfers
that native area to any geometry on the same glued curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeSurfaceCellArea

open Bundle GluedCurve MeasureTheory ThinPartEmbeddedCollar
open scoped UpperHalfPlane ContDiff Manifold ENNReal Topology
open WPNativeBolzaEvaluation (Geometry)
open ThinPartNativeDirichlet (cell)
open R2EOctagonBelyiSide.Action (octagonGroup)
open EigenRegularityNative (nativeVolume)

local notation "C" => 𝓘(ℝ, ℂ)
local notation "B" => SigmaLiftBase.markedComparison
local notation "MarkedGeometry" => R2FMetricTransport.geometry B

/-- The projections in a common cover transition pull back the two actual
metrics to the same hyperbolic metric. -/
theorem metric_eq (G G' : Geometry) : G.metric = G'.metric := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold 𝓘(ℝ, ThinPartFermi.Plane) ω Space := ThinPartRealModel.analytic_manifold
  let L := BolzaCoverUniqueness.witnessIsometry G' G
  have hL (z : ℍ) : G'.projection (L z) = G.projection z :=
    BolzaCoverUniqueness.witnessIsometry_project G' G z
  have hProj (X : Geometry) : IsLocalDiffeomorph C C ω X.projection := by
    intro z
    exact (X.localDiffeo z).comp C Space
      ((ThinPartRealModel.modelEquiv (M := Space)).isLocalDiffeomorph (X.projection z))
  have hd := (hProj G').contMDiff.mdifferentiable (by simp)
  have hdL := (ThinPartIsometryAnalytic.isometry_analytic L).mdifferentiable (by simp)
  have hInner : G.metric.g.inner = G'.metric.g.inner := by
    funext p
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := T3NativeWPCover.surjective G p
    have hs : Function.Surjective (mfderiv C C G.projection z) := by
      let D := (hProj G).mfderivToContinuousLinearEquiv (by simp : (ω : WithTop ℕ∞) ≠ 0) z
      intro y
      obtain ⟨x, hx⟩ := D.surjective y
      change D.toContinuousLinearMap x = y at hx
      rw [(hProj G).mfderivToContinuousLinearEquiv_coe (by simp) z] at hx
      exact ⟨x, hx⟩
    obtain ⟨v₀, rfl⟩ := hs v
    obtain ⟨w₀, rfl⟩ := hs w
    have hNear : (G'.projection ∘ (L : ℍ → ℍ)) =ᶠ[𝓝 z] G.projection :=
      Filter.Eventually.of_forall hL
    have hderiv := hNear.mfderiv_eq (I := C) (I' := C)
    have hcomp (a : TangentSpace C z) :
        mfderiv C C G'.projection (L z) (mfderiv C C L z a) =
          mfderiv C C G.projection z a :=
      (mfderiv_comp_apply_of_eq z (hd (L z)) (hdL z) rfl a).symm.trans
        (congrArg (fun F => F a) hderiv)
    have heq := (G.pullback z v₀ w₀).trans
      ((ThinPartIsometryAnalytic.tangent_metric L z v₀ w₀).symm.trans
        (G'.pullback (L z) (mfderiv C C L z v₀) (mfderiv C C L z w₀)).symm)
    rw [hcomp v₀, hcomp w₀, hL] at heq
    exact heq
  have hMetric (a b : RiemannianMetric (fun p : Space => TangentSpace C p))
      (h : a.inner = b.inner) : a = b := by
    cases a
    cases b
    cases h
    rfl
  change (⟨G.metric.g⟩ : RiemannianBundle (fun p : Space => TangentSpace C p)) = ⟨G'.metric.g⟩
  rw [hMetric _ _ hInner]

theorem cell_measurePreserving (G : Geometry) (o : ℍ) :
    MeasurePreserving G.projection (volume.restrict (cell G.group o)) (nativeVolume G) := by
  have h : (G.quotient : Ambient G.group → Space) ∘ ambientProjection G.group = G.projection :=
    funext G.projection_eq
  refine ⟨?_, BersCellMeasure.source_cell_measure G o⟩
  rw [← h]
  exact (G.quotient.continuous.comp (ambientProjection_continuous G.group)).measurable

private theorem cell_area_eq_atlas (G : Geometry) (o : ℍ) :
    (volume : Measure ℍ).real (cell G.group o) =
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real Set.univ := by
  have hmp := cell_measurePreserving G o
  have h := congrArg (fun μ : Measure Space => μ Set.univ) hmp.map_eq
  change (Measure.map G.projection (volume.restrict (cell G.group o))) Set.univ =
    nativeVolume G Set.univ at h
  rw [Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ] at h
  change ((volume : Measure ℍ) (cell G.group o)).toReal = _
  rw [h]
  exact congrArg (fun μ : Measure Space => μ.real Set.univ) (WPNativeBolzaEvaluation.native_area G)

private theorem arithmetic_cell_area (o : ℍ) :
    (volume : Measure ℍ).real (cell octagonGroup o) = 4 * Real.pi := by
  rw [measureReal_def, PaperSkeleton.BolzaFN.C7Theta.OctagonCellVolume.cell_volume_eq_domain,
    PaperSkeleton.BolzaFN.C7Theta.OctagonTileVolume.domain_volume, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Every native Dirichlet cell of the Bolza reference has area `4π`. -/
theorem cell_area (G : Geometry) (o : ℍ) :
    (volume : Measure ℍ).real (cell G.group o) = 4 * Real.pi := by
  rw [cell_area_eq_atlas G o, metric_eq G MarkedGeometry, ← cell_area_eq_atlas MarkedGeometry o,
    R2FMetricTransport.geometry_group_eq B]
  exact arithmetic_cell_area o

#print axioms metric_eq
#print axioms cell_measurePreserving
#print axioms cell_area

end Bolza.SpectralTrace.NativeSurfaceCellArea

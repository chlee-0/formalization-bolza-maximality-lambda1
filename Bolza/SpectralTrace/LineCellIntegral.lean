/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftSurfaceIntegral
import Bolza.SpectralTrace.SigmaLiftTileIntegral
import Bolza.LoadL2Bound

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineCellIntegral

open GluedCurve MeasureTheory
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison nativeVolume)
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open ThinPartAmbientCharts (action)
open scoped UpperHalfPlane

local notation "B" => markedComparison
private abbrev G := geometry markedComparison
local notation "F" => orientedFundamentalPolygon
local instance : MulAction orientedGroup ℍ := action orientedGroup

/-- An invariant scalar readout on the marked surface contributes one
forty-eighth of its native integral on the oriented triangle. -/
theorem polygon_integral (f : Space → ℝ) (hf : Integrable f (nativeVolume B))
    (hinv : ∀ γ : orientedGroup,
      (fun z => f (G.projection (γ • z))) =ᵐ[volume] fun z => f (G.projection z)) :
    IntegrableOn (f ∘ G.projection) F ∧
      (48 : ℝ) * (∫ z in F, f (G.projection z)) = ∫ x, f x ∂nativeVolume B := by
  obtain ⟨hi, hSurface⟩ := RhoLiftSurfaceIntegral.surface_integral B f hf
  have hTiles := SigmaLiftTileIntegral.integral_surfaceDomain (f ∘ G.projection) hi hinv
  exact ⟨hi.mono_set SigmaLiftTiles.polygon_subset, hTiles.symm.trans hSurface⟩

/-- The squared norm of a scalar sign mode has the same factor even when
the scalar function changes sign between the tiles. -/
theorem polygon_norm_sq (v : Lp ℝ 2 (nativeVolume B)) (χ : orientedGroup → ℝ)
    (hχ : ∀ γ, (χ γ) ^ 2 = 1)
    (hdeck : ∀ γ : orientedGroup,
      (fun z => v (G.projection (γ • z))) =ᵐ[volume] fun z => χ γ * v (G.projection z)) :
    IntegrableOn (fun z => (v (G.projection z)) ^ 2) F ∧
      (48 : ℝ) * (∫ z in F, (v (G.projection z)) ^ 2) = ‖v‖ ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = ∫ x, (v x) ^ 2 ∂nativeVolume B := by
    simpa only [Lp.toLp_coeFn] using
      (LoadL2Bound.l2_norm_sq (nativeVolume B) _ (Lp.memLp v))
  obtain ⟨hi, h⟩ := polygon_integral (fun x => (v x) ^ 2) (Lp.memLp v).integrable_sq (fun γ => by
    filter_upwards [hdeck γ] with z hz
    rw [hz, mul_pow, hχ γ, one_mul])
  exact ⟨hi, h.trans hnorm.symm⟩

/-- The native mean-zero condition passes to the polygon for an invariant
scalar mode. -/
theorem polygon_mean_zero (v : Space → ℝ) (hv : Integrable v (nativeVolume B))
    (hmean : (∫ x, v x ∂nativeVolume B) = 0)
    (hdeck : ∀ γ : orientedGroup,
      (fun z => v (G.projection (γ • z))) =ᵐ[volume] fun z => v (G.projection z)) :
    (∫ z in F, v (G.projection z)) = 0 := by
  have h := (polygon_integral v hv hdeck).2.trans hmean
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

set_option pp.fullNames true in
#print axioms polygon_integral
set_option pp.fullNames true in
#print axioms polygon_norm_sq
set_option pp.fullNames true in
#print axioms polygon_mean_zero

end Bolza.SpectralTrace.LineCellIntegral

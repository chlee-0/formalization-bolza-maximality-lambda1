/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftPairingDensity
import Bolza.SpectralTrace.RhoLiftL2
import Bolza.SpectralTrace.RhoLiftEquivariance
import Bolza.SpectralTrace.SigmaLiftTileIntegral

/-! Integrate the real mixed product over the native tiles and the triangle domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftPairingIntegral

open GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open SigmaLiftBase (nativeVolume)
open SigmaLiftTileIntegral (integral_surfaceDomain)
open ThinPartAmbientCharts (action)
open RhoLiftBase (Intertwiner)
open RhoLiftL2
open scoped UpperHalfPlane BigOperators InnerProductSpace ComplexConjugate

local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (T U : Intertwiner B)

private theorem nativeProduct_invariant (γ : orientedGroup) :
    letI := action orientedGroup
    (fun z => nativeProduct B T U ((geometry B).projection (γ • z))) =ᵐ[volume]
      fun z => nativeProduct B T U ((geometry B).projection z) := by
  letI := action orientedGroup
  obtain ⟨p, c, hc, _, ha⟩ := RhoLiftEquivariance.ae_real_rows B γ
  filter_upwards [ha T, ha U] with z hz hw
  unfold nativeProduct
  calc
    _ = ∑ i, (T (e (p i))) ((geometry B).projection z) *
        (U (e (p i))) ((geometry B).projection z) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hz i, hw i]
      calc
        _ = c i ^ 2 * ((T (e (p i))) ((geometry B).projection z) *
            (U (e (p i))) ((geometry B).projection z)) := by ring
        _ = _ := by rw [hc, one_mul]
    _ = _ := Equiv.sum_comp p (fun i : Fin 3 =>
      (T (e i)) ((geometry B).projection z) * (U (e i)) ((geometry B).projection z))

private theorem integral_nativeProduct :
    (∫ x, nativeProduct B T U x ∂nativeVolume B) =
      ∑ i, inner ℝ (T (e i)) (U (e i)) := by
  calc
    _ = ∑ i : Fin 3, ∫ x, (T (e i)) x * (U (e i)) x ∂nativeVolume B :=
      integral_finsetSum (f := fun (i : Fin 3) (x : Space) => (T (e i)) x * (U (e i)) x)
        Finset.univ (fun i _ => (Lp.memLp (T (e i))).integrable_mul (Lp.memLp (U (e i))))
    _ = _ := Finset.sum_congr rfl fun i _ =>
      RhoLiftPairingDensity.integral_mul_eq_inner (nativeVolume B) (T (e i)) (U (e i))

theorem integral_on_triangle :
    (∫ z in BolzaTriangleGeometry.orientedFundamentalPolygon,
      nativeProduct B T U ((geometry B).projection z)) =
      (1 / 48 : ℝ) * ∑ i, inner ℝ (T (e i)) (U (e i)) := by
  obtain ⟨hint, hsurf⟩ := RhoLiftSurfaceIntegral.surface_integral B _
    (nativeProduct_integrable B T U)
  have htile := integral_surfaceDomain _ hint (nativeProduct_invariant B T U)
  change (∫ z in SigmaLiftTiles.surfaceDomain, nativeProduct B T U ((geometry B).projection z)) =
    48 * (∫ z in BolzaTriangleGeometry.orientedFundamentalPolygon,
      nativeProduct B T U ((geometry B).projection z)) at htile
  rw [hsurf] at htile
  rw [integral_nativeProduct B T U] at htile
  linarith

end Bolza.SpectralTrace.RhoLiftPairingIntegral

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftBase

/-! The underlying surface intertwiner evaluated at an inverse deck motion. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftForwardValue

open MeasureTheory GluedCurve
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryIndex (nativeReduction reduceDeck)
open BolzaTriangleGeometryQuotient (deckProjection)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeDeckLiftVolume (deck_measurePreserving)
open NativeSectorEquivarianceL2 (inversePullback inversePullback_inv_ae)
open RhoLiftBase (Intertwiner)
open SigmaLiftBase (nativeVolume)
open NativeOctahedralRowsRepresentation (rho)

local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (T : Intertwiner B)

theorem forward_value (γ : orientedGroup) (i : Fin 3) :
    (fun x : Space => (T (e i)) (curveDeckAction B (deckProjection γ) x)) =ᵐ[nativeVolume B]
      (T (rho B (nativeReduction γ)⁻¹ (e i)) : Space → ℝ) := by
  let d := deckProjection γ
  have hd : reduceDeck d = nativeReduction γ := by
    change reduceDeck (deckProjection γ) = nativeReduction γ
    rw [reduceDeck, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
  have h := DFunLike.congr_fun (T.isIntertwining' (d⁻¹)) (e i)
  change T (rho B (reduceDeck (d⁻¹)) (e i)) =
    inversePullback (nativeVolume B) (curveDeckAction B) (deck_measurePreserving B) ℝ (d⁻¹)
      (T (e i)) at h
  rw [map_inv, hd] at h
  rw [h]
  exact (inversePullback_inv_ae (nativeVolume B) (curveDeckAction B)
    (deck_measurePreserving B) d (T (e i))).symm

end Bolza.SpectralTrace.RhoLiftForwardValue

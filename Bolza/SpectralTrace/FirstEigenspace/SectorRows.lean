/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.FirstEigenspace.Deck
import Bolza.SpectralTrace.NativeOctahedralRowsRepresentation
import Mathlib.RepresentationTheory.Intertwining

/-! The signed deck rows of a native rotation intertwiner. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstEigenspace.SectorRows

open GluedCurve MeasureTheory GeneratorTransport
open scoped ENNReal
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open BolzaTriangleGeometryIndex (reduceDeck)
open EigenRegularityNative (nativeVolume)
open NativeDeckLiftVolume (deck_measurePreserving)
open NativeOctahedralRowsRepresentation (rho hgen hqrow)
open NativeSectorEquivarianceL2 (inversePullback_inv_ae)

local notation "b" => Pi.basisFun ℝ (Fin 3)
variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
local notation "μ" => nativeVolume (geometry B)

private theorem forward_row
    (T : Representation.IntertwiningMap ((rho B).comp reduceDeck) (Deck.pullback B))
    (d : deckQuotient) (i j : Fin 3) (s : ℝ)
    (hrow : rho B (reduceDeck d⁻¹) (b i) = s • b j) :
    (fun p => (T (b i)) (curveDeckAction B d p)) =ᵐ[μ]
      fun p => s * (T (b j)) p := by
  have ht := DFunLike.congr_fun (T.isIntertwining' d⁻¹) (b i)
  change T (rho B (reduceDeck d⁻¹) (b i)) = Deck.pullback B d⁻¹ (T (b i)) at ht
  rw [hrow, map_smul] at ht
  have he : (Deck.pullback B d⁻¹ (T (b i)) : Space → ℝ) =ᵐ[μ]
      fun p => (T (b i)) (curveDeckAction B d p) :=
    inversePullback_inv_ae μ (curveDeckAction B) (deck_measurePreserving B) d (T (b i))
  rw [← ht] at he
  exact he.symm.trans (Lp.coeFn_smul s (T (b j)))

theorem forward_rows
    (T : Representation.IntertwiningMap ((rho B).comp reduceDeck) (Deck.pullback B)) :
    (∀ (g : Generator) (i : Fin 3),
      (fun p => (T (b i)) (g.homeomorph p)) =ᵐ[μ]
        fun p => NativeTraceCovariance.trialSign g i *
          (T (b (NativeTraceCovariance.axes g i))) p) ∧
    (∀ i : Fin 3,
      (fun p => (T (b i)) (GlobalQuarter.homeomorph p)) =ᵐ[μ]
        fun p => NativeQuarterCovariance.frameSign i *
          (T (b (NativeQuarterCovariance.framePerm i))) p) := by
  obtain ⟨lift, q, hlift, hq, _⟩ := NativeDeckLift.exists_native_lifts B
  constructor
  · intro g i
    have hrow := forward_row B T (lift g) i _ _ (hgen B g (lift g) (hlift g) i)
    rwa [hlift g] at hrow
  · intro i
    have hrow := forward_row B T q i _ _ (hqrow B q hq i)
    rwa [hq] at hrow

end Bolza.SpectralTrace.FirstEigenspace.SectorRows

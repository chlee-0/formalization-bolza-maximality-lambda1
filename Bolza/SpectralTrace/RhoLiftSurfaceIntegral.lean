/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftCellMeasure
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.SpectralTrace.SigmaLiftTileDomain

/-! Transfer an integrable native scalar to the tiled surface domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftSurfaceIntegral

open GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2EOctagonBelyiSide.Action (octagonGroup)
open SigmaLiftBase (nativeVolume)
open SigmaLiftTiles (surfaceDomain)
open SigmaLiftTileDomain (surfaceDomain_fundamental)
open SigmaLiftCellMeasure (cell_measurePreserving)
open ThinPartAmbientCharts (action)
open ThinPartNativeDirichlet (cell)
open scoped UpperHalfPlane

theorem surface_integral {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
    (f : Space → ℝ) (hf : Integrable f (nativeVolume B)) :
    IntegrableOn (f ∘ (geometry B).projection) surfaceDomain ∧
      (∫ z in surfaceDomain, f ((geometry B).projection z)) = ∫ x, f x ∂nativeVolume B := by
  let G := geometry B
  letI := action octagonGroup
  letI : Countable octagonGroup := NativeFundamentalDomain.bolza_countable G
  letI : SMulInvariantMeasure octagonGroup ℍ volume :=
    NativeDeckVolume.invariant G.group G.disjoint G.analytic
  letI : MeasurableConstSMul octagonGroup ℍ :=
    ⟨fun g => (NativeDeckVolume.measurePreserving G.group G.disjoint G.analytic g).measurable⟩
  let x := UpperHalfPlane.I
  have hc : IsFundamentalDomain octagonGroup (cell G.group x) volume :=
    NativeFundamentalDomain.isFundamentalDomain G.group G.disjoint G.analytic x
  have hm := cell_measurePreserving B x
  have hinv (g : octagonGroup) (z : ℍ) : f (G.projection (g • z)) = f (G.projection z) :=
    congrArg f (BolzaCoverUniqueness.deck_project G (g : G.group) z)
  have hcell := (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine ⟨(hc.integrableOn_iff surfaceDomain_fundamental hinv).mp hcell, ?_⟩
  calc
    _ = ∫ z in cell G.group x, f (G.projection z) :=
      surfaceDomain_fundamental.setIntegral_eq hc hinv
    _ = _ := by
      have he := integral_map hm.measurable.aemeasurable
        (f := f) (hm.map_eq.symm ▸ hf.aestronglyMeasurable)
      rw [hm.map_eq] at he
      exact he.symm

end Bolza.SpectralTrace.RhoLiftSurfaceIntegral

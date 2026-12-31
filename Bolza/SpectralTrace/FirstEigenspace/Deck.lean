/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.FirstEigenspace.DeckPullback
import Bolza.SpectralTrace.NativeSectorEquivarianceL2

/-! Naturality of the full native eigenspace under the geometric deck action. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstEigenspace.Deck

open GluedCurve MeasureTheory
open scoped ENNReal
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open EigenRegularityNative (eigenspaceAt nativeVolume)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

def pullback {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N)) :
    Representation ℝ deckQuotient (Lp ℝ 2 (nativeVolume (geometry B))) :=
  NativeSectorEquivarianceL2.inversePullback (nativeVolume (geometry B))
    (curveDeckAction B) (NativeDeckLiftVolume.deck_measurePreserving B) ℝ

set_option backward.isDefEq.respectTransparency false in
theorem pullback_mem_eigenspace {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
    (A : ThinPartAmbientL2.Cover (geometry B).group (geometry B).disjoint)
    (d : deckQuotient) (e : ℝ) (x : Lp ℝ 2 (nativeVolume (geometry B)))
    (hx : x ∈ eigenspaceAt (geometry B) A e) :
    pullback B d x ∈ eigenspaceAt (geometry B) A e :=
  DeckPullback.comp_mem_eigenspace B A d⁻¹ e x hx

/-- The restricted representation on the complete native eigenspace. -/
def eigenspaceAction {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
    (A : ThinPartAmbientL2.Cover (geometry B).group (geometry B).disjoint) (e : ℝ) :
    Representation ℝ deckQuotient (eigenspaceAt (geometry B) A e) where
  toFun d :=
    ((pullback B d).comp (eigenspaceAt (geometry B) A e).subtype).codRestrict _
      (fun x => pullback_mem_eigenspace B A d e x x.property)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change pullback B 1 x = x
    rw [map_one, Module.End.one_apply]
  map_mul' d g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change pullback B (d * g) x = pullback B d (pullback B g x)
    rw [map_mul, Module.End.mul_apply]

end Bolza.SpectralTrace.FirstEigenspace.Deck

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberWalls
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Native chamber integration for a given family of measurable lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeConeChamberPartition

open Bundle Complex GluedCurve MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, Plane)
local notation "crd" => SphereGeneratorAction.coordinates
local notation "Label" => ThinPartCoordinateChambers.Label
local notation "chamber" => ThinPartCoordinateChambers.sourceChamber crd

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A supplied family of native measurable lifts gives the signed chamber
partition on those exact maps. No choice of a second lift family is made. -/
theorem chamber_integrals_of_lifts (D : Label → Space ≃ᵐ Space)
    (hD : ∀ g p, crd (D g p) = ThinPartCoordinateChambers.motion g (crd p)) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (∀ g, MeasurePreserving (D g) vol vol) →
      ∀ f : Space → ℝ, Integrable f vol →
        (∫ p, f p ∂vol) = ∑ g : Label, ∫ p in chamber, f ((D g).symm p) ∂vol := by
  classical
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  intro hm f hi
  let F (g : Label) : Space ≃ᵐ Space := (D g).symm
  have hPres (g : Label) : MeasurePreserving (F g) vol vol :=
    MeasurePreserving.symm (D g) (hm g)
  have hT : MeasurableSet (chamber : Set Space) :=
    NativeChamberLabels.coordinates_measurable ThinPartCoordinateChambers.chamber_open.measurableSet
  have hTiles := ThinPartCoordinateChambers.source_tiles crd
    (fun g => (D g).toEquiv) hD
  obtain ⟨h0, hp, hn⟩ := NativeChamberWalls.coordinate_walls_null G
  have hCover : ∀ᵐ p ∂vol, p ∈ ⋃ g : Label, F g '' chamber := by
    filter_upwards [ThinPartCoordinateChambers.regular_pull_ae vol crd h0 hp hn] with p hreg
    change p ∈ ⋃ g : Label, ((D g).toEquiv).symm '' chamber
    rw [hTiles.2]
    exact hreg
  have hSets (g : Label) : MeasurableSet (F g '' chamber) :=
    (F g).measurableEmbedding.measurableSet_image.mpr hT
  have hSum := integral_iUnion_ae (fun g => (hSets g).nullMeasurableSet)
    (fun g k hne => (hTiles.1 hne).aedisjoint)
    (hi.integrableOn : IntegrableOn f (⋃ g : Label, F g '' chamber) vol)
  rw [← integral_eq_setIntegral hCover f, tsum_fintype] at hSum
  refine hSum.trans ?_
  apply Finset.sum_congr rfl
  intro g _
  exact (hPres g).setIntegral_image_emb (F g).measurableEmbedding f chamber

end Bolza.NativeConeChamberPartition

#print axioms Bolza.NativeConeChamberPartition.chamber_integrals_of_lifts

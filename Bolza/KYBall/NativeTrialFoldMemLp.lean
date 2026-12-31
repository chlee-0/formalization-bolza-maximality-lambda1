/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialFoldedMoments
import Bolza.KYBall.AreaNormalizationDensity

/-! A chamber bound controls the square-integrability of the native folded load. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeTrialFoldMemLp

open Bundle GluedCurve MeasureTheory Set
open scoped BigOperators Manifold UpperHalfPlane
open ThinPartCoordinateChambers
open WPNativeBolzaEvaluation (Geometry)

local notation "crd" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private theorem regular_ae (G : Geometry) : ∀ᵐ p ∂μ[G], crd p ∈ regular := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨h0, hp, hn⟩ := NativeChamberWalls.coordinate_walls_null G
  exact regular_pull_ae μ[G] crd h0 hp hn

/-- Extending a seed to the closed faces preserves the folded native field
almost everywhere when the seeds agree on the realized open chamber. -/
theorem extend_ae_eq_of_eqOn (G : Geometry) {f g : V → V}
    (hfg : EqOn f g (chamber ∩ range crd)) :
    (fun p => OctagonTrialFold.extend f (crd p)) =ᵐ[μ[G]]
      (fun p => OctagonTrialFold.extend g (crd p)) := by
  filter_upwards [regular_ae G] with p hp
  obtain ⟨k, hk⟩ := chamber_exists (crd p) hp
  obtain ⟨D, hD, _⟩ := NativeChamberLabels.realized G k
  have hr : motion k (crd p) ∈ range crd := ⟨D p, hD p⟩
  rw [NativeTrialFoldedMoments.extend_of_open_label f k hk,
    NativeTrialFoldedMoments.extend_of_open_label g k hk, hfg ⟨hk, hr⟩]

/-- A component of the folded field is in native L² when the seed has
measurable components and a common bound in the open ordered chamber.
The actual coordinate walls have zero native measure. -/
theorem memLp (G : Geometry) (seed : V → V) (i : Fin 3) (B : ℝ)
    (hMeas : ∀ j, Measurable (fun x => seed x j))
    (hBound : ∀ x ∈ chamber, ∀ j, ‖seed x j‖ ≤ B) :
    MemLp (fun p : Space => OctagonTrialFold.extend seed (crd p) i) 2 μ[G] := by
  classical
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : IsFiniteMeasure μ[G] := AreaNormalizationDensity.reference_finite G
  have hReg := regular_ae G
  let S (g : Label) : Set Space := crd ⁻¹' tile g
  let v (g : Label) (p : Space) : ℝ := (motion g).symm (seed (motion g (crd p))) i
  have hS (g : Label) : MeasurableSet (S g) :=
    NativeChamberLabels.coordinates_measurable
      ((motion g).continuous.measurable chamber_open.measurableSet)
  have hV (g : Label) : Measurable (v g) := by
    change Measurable (fun p => sign (g.2 (g.1.symm i)) *
      seed (motion g (crd p)) (g.1.symm i))
    exact measurable_const.mul ((hMeas _).comp
      ((motion g).continuous.measurable.comp NativeChamberLabels.coordinates_measurable))
  have hEq : (fun p => ∑ g : Label, (S g).indicator (v g) p) =ᵐ[μ[G]]
      fun p => OctagonTrialFold.extend seed (crd p) i := by
    filter_upwards [hReg] with p hp'
    obtain ⟨g, hg⟩ := chamber_exists (crd p) hp'
    change (∑ k : Label, (S k).indicator (v k) p) = _
    rw [Finset.sum_eq_single g, indicator_of_mem (show p ∈ S g from hg)]
    · exact (congrFun (NativeTrialFoldedMoments.extend_of_open_label seed g hg) i).symm
    · intro k _ hkg
      apply indicator_of_notMem
      intro hk
      exact (Set.disjoint_left.mp (tile_disjoint hkg)) (show crd p ∈ tile k from hk) hg
    · simp
  have hSum : AEStronglyMeasurable (fun p => ∑ g : Label, (S g).indicator (v g) p) μ[G] :=
    (Finset.measurable_sum _ (fun g _ => (hV g).indicator (hS g))).aestronglyMeasurable
  apply MemLp.of_bound (hSum.congr hEq) B
  filter_upwards [hReg] with p hp'
  obtain ⟨g, hg⟩ := chamber_exists (crd p) hp'
  rw [NativeTrialFoldedMoments.extend_of_open_label seed g hg]
  change ‖sign (g.2 (g.1.symm i)) * seed (motion g (crd p)) (g.1.symm i)‖ ≤ B
  rw [Real.norm_eq_abs, abs_mul, sign_abs, one_mul, ← Real.norm_eq_abs]
  exact hBound _ hg _

end Bolza.KYBall.NativeTrialFoldMemLp

#print axioms Bolza.KYBall.NativeTrialFoldMemLp.memLp

#print axioms Bolza.KYBall.NativeTrialFoldMemLp.extend_ae_eq_of_eqOn

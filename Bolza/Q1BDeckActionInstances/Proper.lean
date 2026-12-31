/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPNativeBolzaEvaluation
public import Bolza.Q1BDeckActionInstances.CoveringFiber
public import Bolza.Q1BDeckActionInstances.MetricTransport

@[expose] public section

namespace Bolza.Q1BDeckActionInstances.Proper

open Metric Set ThinPartAmbientCharts ThinPartEmbeddedCollar Topology WPNativeBolzaEvaluation
open scoped UpperHalfPlane

private theorem projectionCoveringAction (G : Geometry) :
    letI := action G.group
    IsQuotientCoveringMap G.projection G.group := by
  letI := action G.group
  have hcomp : (G.quotient : Ambient G.group → GluedCurve.Space) ∘ ambientProjection G.group =
      G.projection := funext G.projection_eq
  rw [← hcomp]
  exact (projection_covering_action G.group G.disjoint).homeomorph_comp G.quotient

/-- Evaluation is continuous for each element of the witness deck group. -/
theorem continuousConstSMul (G : Geometry) :
    letI := action G.group
    ContinuousConstSMul G.group ℍ := by
  letI := action G.group
  exact (projectionCoveringAction G).toContinuousConstSMul

/-- Evaluating at one point embeds the compact-pair transporters into a bounded
part of a closed discrete covering fiber. -/
theorem properlyDiscontinuousSMul (G : Geometry) :
    letI := action G.group
    ProperlyDiscontinuousSMul G.group ℍ := by
  letI := action G.group
  constructor
  intro K L hK hL
  let z : ℍ := UpperHalfPlane.I
  let S : Set G.group := {g | ((g • ·) '' K ∩ L).Nonempty}
  have hisometry (g : G.group) : Isometry (fun x : ℍ => g • x) := by
    change Isometry ((g : ℍ ≃ᵢ ℍ) : ℍ → ℍ)
    exact (g : ℍ ≃ᵢ ℍ).isometry
  obtain ⟨R, hball⟩ := MetricTransport.eval_transporters_subset_closedBall
    (fun (g : G.group) (x : ℍ) => g • x) hisometry hK hL z
  have hcover : IsQuotientCoveringMap G.projection G.group := projectionCoveringAction G
  letI := hcover.isCancelSMul
  have himage : (fun g : G.group => g • z) '' S ⊆
      closedBall z R ∩ G.projection ⁻¹' {G.projection z} := by
    intro w hw
    refine ⟨hball hw, ?_⟩
    obtain ⟨g, _, rfl⟩ := hw
    change G.projection (g • z) = G.projection z
    exact hcover.map_smul g
  have hfinite := CoveringFiber.finite_in_closedBall
    hcover.isCoveringMap z (G.projection z) R
  change S.Finite
  apply (hfinite.subset himage).of_finite_image
  intro g _ k _ hgk
  exact IsCancelSMul.right_cancel g k z hgk

end Bolza.Q1BDeckActionInstances.Proper

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm
import Batteries.Tactic.OpenPrivate

/-! Branches of the same ordinary coarse Belyi coordinate differ by one
actual triangle motion on a neighborhood of the given basepoint. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYCoarseBranchMotion

open Filter Set Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (triangleGroup pOct pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient betaOct branchValues)
open R2EOctagonBelyiSide.OctagonOrdinaryGerm (degree_one_of_ordinary)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2CCyclicCoverIdentification (betaC)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)
open OctagonMarkedDeveloping (comparisonIsometry beta_projection)

open private upstairs_left_inverse from Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm

/-- Two continuous readouts in the same coarse fiber are related by a single
motion near an ordinary basepoint. The equality is on the literal developed
cover. -/
theorem eventually_triangleMotion_of_same_value {α : Type*} [TopologicalSpace α]
    (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    {x : α} {f g : α → ℍ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hOrd : betaC (G.projection (comparisonIsometry G F (f x))) ∈ branchValuesᶜ)
    (h : (fun t => betaC (G.projection (comparisonIsometry G F (g t)))) =ᶠ[𝓝 x]
      (fun t => betaC (G.projection (comparisonIsometry G F (f t))))) :
    ∃ a : triangleGroup, f =ᶠ[𝓝 x] fun t => (a : ℍ ≃ᵢ ℍ) (g t) := by
  have hOrbit : ∀ᶠ t in 𝓝 x, pTriangle (g t) = pTriangle (f t) := h.mono fun t ht => by
    change betaC (G.projection (comparisonIsometry G F (g t))) =
      betaC (G.projection (comparisonIsometry G F (f t))) at ht
    rw [beta_projection G F (g t), beta_projection G F (f t)] at ht
    exact N.map.injective ht
  obtain ⟨a, ha⟩ := (ambientProjection_eq_iff triangleGroup (g x) (f x)).mp hOrbit.self_of_nhds
  let j : α → ℍ := fun t => (a : ℍ ≃ᵢ ℍ) (g t)
  have hj : ContinuousAt j x := (a : ℍ ≃ᵢ ℍ).continuous.continuousAt.comp hg
  have hjx : j x = f x := ha
  have hCoe : ∀ᶠ t in 𝓝 x, pTriangle (j t) = pTriangle (f t) := hOrbit.mono fun t ht =>
    ((ambientProjection_eq_iff triangleGroup (g t) (j t)).mpr ⟨a, rfl⟩).symm.trans ht
  have hReg : betaOct N (pOct (f x)) ∈ branchValuesᶜ := by
    rw [beta_projection G F (f x)] at hOrd
    exact hOrd
  have hl := upstairs_left_inverse N (f x) (degree_one_of_ordinary N (f x) hReg)
  have hjT : Tendsto j (𝓝 x) (𝓝 (f x)) := by
    simpa only [hjx] using hj.tendsto
  refine ⟨a, ?_⟩
  filter_upwards [hf.eventually hl, hjT.eventually hl, hCoe] with t hft hjt ht
  have he : betaOct N (pOct (j t)) = betaOct N (pOct (f t)) := congrArg N.map ht
  rw [he] at hjt
  exact hft.symm.trans hjt

end Bolza.KYBall.KYCoarseBranchMotion

#print axioms Bolza.KYBall.KYCoarseBranchMotion.eventually_triangleMotion_of_same_value

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYCoarseBranchSchwarzian
import Bolza.KYBall.KYCoarseOrdinaryInverse

/-! The Schwarzian of local inverses descends to the ordinary affine
part of the normalized sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarsePotential

open Filter Set Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2CCyclicCoverIdentification (betaC)
open OctagonMarkedDeveloping (comparisonIsometry beta_projection)
open KYRatioSchwarzian (schwarzian logDerivative)

def ordinary : Set ℂ := (fun w : ℂ => (w : OnePoint ℂ)) ⁻¹' branchValuesᶜ

private theorem ordinary_open : IsOpen ordinary := by
  have hFinite : branchValues.Finite := by
    unfold branchValues
    exact ((finite_singleton _).insert _).insert _
  exact hFinite.isClosed.isOpen_compl.preimage OnePoint.continuous_coe

private theorem exists_branch (N : Normalization) (w : ℂ) (hw : w ∈ ordinary) :
    ∃ g : ℂ → ℍ, ContinuousAt g w ∧ AnalyticAt ℂ (fun v => (g v : ℂ)) w ∧
      deriv (fun v => (g v : ℂ)) w ≠ 0 ∧
      (fun v => N.map (pTriangle (g v))) =ᶠ[𝓝 w] (fun v => (v : OnePoint ℂ)) := by
  let a := N.map.symm (w : OnePoint ℂ)
  let z := a.out
  have hz : N.map (pTriangle z) = (w : OnePoint ℂ) := by
    have h : pTriangle z = a := Quotient.out_eq a
    rw [h, N.map.apply_symm_apply]
  obtain ⟨g, _, hc, ha, hd, hb⟩ := KYCoarseOrdinaryInverse.exists_branch N z w hz hw
  exact ⟨g, hc, ha, hd, hb⟩

private def branch (N : Normalization) (w : ℂ) (hw : w ∈ ordinary) : ℂ → ℍ :=
  Classical.choose (exists_branch N w hw)

/-- The affine potential on the ordinary locus. The exceptional points
are omitted from the local identification and the holomorphy theorem. -/
noncomputable def potential (N : Normalization) (w : ℂ) : ℂ := by
  classical
  exact if hw : w ∈ ordinary then schwarzian (fun v => (branch N w hw v : ℂ)) w else 0

/-- Any regular local inverse computes the descended potential. -/
theorem potential_of_branch (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {w : ℂ} (hw : w ∈ ordinary)
    {g : ℂ → ℍ} (ha : AnalyticAt ℂ (fun v => (g v : ℂ)) w)
    (hd : deriv (fun v => (g v : ℂ)) w ≠ 0)
    (hb : (fun v => N.map (pTriangle (g v))) =ᶠ[𝓝 w] (fun v => (v : OnePoint ℂ))) :
    potential N w = schwarzian (fun v => (g v : ℂ)) w := by
  let h := branch N w hw
  have hSpec : ContinuousAt h w ∧ AnalyticAt ℂ (fun v => (h v : ℂ)) w ∧
      deriv (fun v => (h v : ℂ)) w ≠ 0 ∧
      (fun v => N.map (pTriangle (h v))) =ᶠ[𝓝 w] (fun v => (v : OnePoint ℂ)) :=
    Classical.choose_spec (exists_branch N w hw)
  obtain ⟨hhc, _, _, hhb⟩ := hSpec
  have hOrd : betaC (G.projection (comparisonIsometry G F (h w))) ∈ branchValuesᶜ := by
    have hAt : N.map (pTriangle (h w)) = (w : OnePoint ℂ) := hhb.self_of_nhds
    rw [beta_projection G F, hAt]
    exact hw
  have hProj : (fun v => betaC (G.projection (comparisonIsometry G F (g v)))) =ᶠ[𝓝 w]
      (fun v => betaC (G.projection (comparisonIsometry G F (h v)))) := by
    filter_upwards [hb, hhb] with v hv hhv
    change N.map (pTriangle (g v)) = (v : OnePoint ℂ) at hv
    change N.map (pTriangle (h v)) = (v : OnePoint ℂ) at hhv
    rw [beta_projection G F, beta_projection G F, hv, hhv]
  have hc : ContinuousAt g w :=
    UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr ha.continuousAt
  unfold potential
  rw [dif_pos hw]
  exact KYCoarseBranchSchwarzian.eq_of_same_value G F hhc hc ha hd hOrd hProj

/-- The descended affine potential is analytic at every ordinary value. -/
theorem potential_analyticAt (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {w : ℂ} (hw : w ∈ ordinary) :
    AnalyticAt ℂ (potential N) w := by
  obtain ⟨g, _, ha, hd, hb⟩ := exists_branch N w hw
  have hLog : AnalyticAt ℂ (logDerivative (deriv (fun v => (g v : ℂ)))) w :=
    ha.deriv.deriv.div ha.deriv hd
  have hS : AnalyticAt ℂ (schwarzian (fun v => (g v : ℂ))) w :=
    hLog.deriv.sub ((hLog.pow 2).div analyticAt_const (by norm_num))
  apply hS.congr
  filter_upwards [ordinary_open.mem_nhds hw, ha.eventually_analyticAt,
    ha.deriv.continuousAt.eventually_ne hd, hb.eventuallyEq_nhds] with v hv hva hvd hvb
  exact (potential_of_branch G F hv hva hvd hvb).symm

end Bolza.KYBall.KYCoarsePotential

#print axioms Bolza.KYBall.KYCoarsePotential.potential_of_branch
#print axioms Bolza.KYBall.KYCoarsePotential.potential_analyticAt

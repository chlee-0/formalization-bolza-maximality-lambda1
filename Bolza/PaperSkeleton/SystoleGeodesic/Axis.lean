/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SystoleGeodesic.Axis

open Topology Set
open Model Geodesics
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartMinimizingAxis
open ThinPartClosedLoops ThinPartAmbientLengthMetric
open scoped UpperHalfPlane ContDiff Manifold ENNReal

private def axisLoop (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (ell : ℝ) [NeZero ell]
    (hΓ : periodGroup ell ≤ Γ) (hell : 0 < ell) :
    Path (projectedAxis ell Γ hΓ 0) (projectedAxis ell Γ hΓ 0) :=
  loopPath Γ (projectedAxis ell Γ hΓ) (projectedAxis_continuous ell Γ hΓ)
    (projectedAxis_lift_endpoints ell Γ hΓ hell).1

private theorem axisLoop_variation (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (ell : ℝ) [NeZero ell]
    (hΓ : periodGroup ell ≤ Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    let d := (emetric Γ h ha).toPseudoEMetricSpace
    @eVariationOn unitInterval inferInstance (Ambient Γ)
      d.toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (Ambient Γ) d)
      (axisLoop Γ ell hΓ hell) univ = ENNReal.ofReal ell := by
  apply le_antisymm
  · letI := chartedSpace Γ h
    have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) 1 (projectedAxis ell Γ hΓ) :=
      (projectedAxis_analytic ell Γ hΓ h ha).of_le (by simp)
    exact (C1_variation_le Γ h ha (projectedAxis ell Γ hΓ) hg).trans_eq
      (projectedAxis_length ell Γ hΓ h ha hell)
  · exact noncontractible_variation_lower Γ h ha ell hmin (axisLoop Γ ell hΓ hell)
      (projectedAxis_noncontractible Γ ell hΓ h hell)

private theorem projectedAxis_local_distance (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (ell : ℝ) [NeZero ell]
    (hΓ : periodGroup ell ≤ Γ) (hell : 0 < ell) (s : ℝ) :
    letI := emetric Γ h ha
    ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      edist (projectedAxis ell Γ hΓ t) (projectedAxis ell Γ hΓ u) =
        ENNReal.ofReal (ell * |t - u|) := by
  letI := emetric Γ h ha
  obtain ⟨r, hr, hd⟩ := projection_local_distance Γ h ha (lift ell (0, s))
  have hball (t : ℝ) (ht : |t - s| < r / ell) :
      lift ell (0, t) ∈ Metric.ball (lift ell (0, s)) r := by
    rw [Metric.mem_ball, axis_distance, abs_mul, abs_of_pos hell, mul_comm]
    exact (lt_div_iff₀ hell).mp ht
  refine ⟨r / ell, div_pos hr hell, ?_⟩
  intro t u ht hu
  rw [projectedAxis_native, projectedAxis_native,
    hd _ (hball t ht) _ (hball u hu), edist_dist, axis_distance, abs_mul, abs_of_pos hell]

/-- Transport the normalized minimizing axis to the actual surface metric and topology. -/
theorem exists_of_normalized_axis (X : Surface) (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (e : Ambient Γ ≃ₜ X.carrier)
    (he : letI := emetric Γ h ha
          letI := intrinsicPseudoMetric X
          Isometry e)
    (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    ∃ c : SimpleGeodesic X, ENNReal.ofReal c.length = systole X := by
  letI := emetric Γ h ha
  letI := intrinsicPseudoMetric X
  let p := axisLoop Γ ell hΓ hell
  let c : SimpleGeodesic X :=
    { base := e (projectedAxis ell Γ hΓ 0)
      path := p.map e.continuous
      length := ell
      positive := hell
      essential := fun hn => projectedAxis_noncontractible Γ ell hΓ h hell
        ((null_map_iff e p).mp hn)
      simple := by
        intro t ht u hu htu
        apply Subtype.ext
        exact projectedAxis_injOn ell Γ hΓ hell hmin
          ⟨t.property.1, ht⟩ ⟨u.property.1, hu⟩ (e.injective htu)
      periodicExtension := fun t => e (projectedAxis ell Γ hΓ t)
      periodic := fun t => congrArg e (projectedAxis_period ell Γ hΓ t)
      agrees := fun _ => rfl
      locallyGeodesic := by
        intro s
        obtain ⟨r, hr, hd⟩ := projectedAxis_local_distance Γ h ha ell hΓ hell s
        exact ⟨r, hr, fun t u ht hu => (he.edist_eq _ _).trans (hd t u ht hu)⟩
      variation := by
        exact (ThinPartSourceThin.variation_isometry e he p).trans
          (axisLoop_variation Γ h ha ell hΓ hell hmin) }
  refine ⟨c, le_antisymm ?_ (systole_le_length c)⟩
  change ENNReal.ofReal ell ≤ ThinPartSourceThin.rectifiableSystole X.carrier
  rw [ThinPartSourceThin.rectifiableSystole_isometry e he]
  apply le_sInf
  rintro L ⟨x, q, hq, hL, _⟩
  exact (noncontractible_variation_lower Γ h ha ell hmin q hq).trans_eq hL

end Bolza.PaperSkeleton.SystoleGeodesic.Axis

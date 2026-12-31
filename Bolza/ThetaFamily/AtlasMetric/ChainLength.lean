/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainMetric
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.ChainLength

open scoped ENNReal NNReal unitInterval
open Filter Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric

universe u v
variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
variable {A : MobiusAtlas.{u, v} X} {x y z : X}

/-- Affine subsegments give the Lipschitz bound with constant equal to the link cost. -/
theorem link_lipschitz (L : Link A x y) :
    letI : MetricSpace X := chainMetric A
    LipschitzWith (⟨L.cost, L.cost_nonneg⟩ : ℝ≥0) L.path := by
  letI : MetricSpace X := chainMetric A
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change chainDist A (L.path s) (L.path t) ≤ L.cost * dist (s : ℝ) (t : ℝ)
  rw [Real.dist_eq, ← L.cost_sub s t]
  simpa only [Chain.cost, add_zero] using chainDist_le_cost A (.cons (L.sub s t) (.nil _))

/-- At each parameter the exact speed law holds on a neighborhood in the
parameter interval, including at the two endpoints. -/
theorem link_locally_constant_speed (L : Link A x y) (t : unitInterval) :
    ∀ᶠ s in 𝓝 t, chainDist A (L.path t) (L.path s) = L.cost * |(t : ℝ) - s| := by
  obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A L.index (L.mem_dom t)
  let V := chartPreimage A L.index (ball (A.chart L.index (L.path t)) (R / 4))
  have ht : L.path t ∈ V := ⟨L.mem_dom t, mem_ball_self (by positivity)⟩
  have hV : IsOpen V := isOpen_chartPreimage A L.index isOpen_ball
  have hmem : ∀ᶠ s in 𝓝 t, L.path s ∈ V := L.path.continuous.continuousAt.eventually (hV.mem_nhds ht)
  filter_upwards [hmem] with s hs
  exact (chainDist_eq_chart_dist A L.index _ hR hball ht hs).trans (L.dist_path t s)

/-- Metric path length is the total variation over the parameter interval. -/
def pathLength (A : MobiusAtlas.{u, v} X) (γ : Path x y) : ℝ≥0∞ :=
  letI : MetricSpace X := chainMetric A
  eVariationOn γ.extend (Icc (0 : ℝ) 1)

theorem link_length_le (L : Link A x y) : pathLength A L.path ≤ ENNReal.ofReal L.cost := by
  letI : MetricSpace X := chainMetric A
  let K : ℝ≥0 := ⟨L.cost, L.cost_nonneg⟩
  have h : LipschitzOnWith K L.path.extend (Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [L.path.extend_apply hs, L.path.extend_apply ht]
    exact (link_lipschitz L).dist_le_mul ⟨s, hs⟩ ⟨t, ht⟩
  change eVariationOn L.path.extend (Icc (0 : ℝ) 1) ≤ _
  calc
    _ ≤ (K : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
      h.comp_eVariationOn_le (mapsTo_id _)
    _ = ENNReal.ofReal L.cost := by
      simp only [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      change (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ)
      rw [ENNReal.ofReal_coe_nnreal]

private theorem trans_length_le (γ : Path x y) (η : Path y z) :
    pathLength A (γ.trans η) ≤ pathLength A γ + pathLength A η := by
  letI : MetricSpace X := chainMetric A
  let f : ℝ → X := (γ.trans η).extend
  have hleft : eVariationOn f (Icc (0 : ℝ) (1 / 2)) ≤ pathLength A γ := by
    have he : EqOn f (γ.extend ∘ fun t : ℝ => 2 * t) (Icc 0 (1 / 2)) :=
      fun _ ht => Path.extend_trans_of_le_half γ η ht.2
    rw [eVariationOn.eq_of_eqOn he]
    refine eVariationOn.comp_le_of_monotoneOn (s := Icc 0 1) (t := Icc 0 (1 / 2))
      γ.extend (fun t : ℝ => 2 * t) ?_ ?_
    · intro a ha b hb hab
      dsimp
      linarith
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hright : eVariationOn f (Icc (1 / 2 : ℝ) 1) ≤ pathLength A η := by
    have he : EqOn f (η.extend ∘ fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) :=
      fun _ ht => Path.extend_trans_of_half_le γ η ht.1
    rw [eVariationOn.eq_of_eqOn he]
    refine eVariationOn.comp_le_of_monotoneOn (s := Icc 0 1) (t := Icc (1 / 2) 1)
      η.extend (fun t : ℝ => 2 * t - 1) ?_ ?_
    · intro a ha b hb hab
      dsimp
      linarith
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hadd := eVariationOn.Icc_add_Icc (s := univ) f (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at hadd
  change eVariationOn f (Icc (0 : ℝ) 1) ≤ _
  rw [← hadd]
  exact add_le_add hleft hright

/-- Concatenation of the lifted links has length at most the sum of the link costs. -/
theorem exists_path_le_cost (c : Chain A x y) :
    ∃ γ : Path x y, pathLength A γ ≤ ENNReal.ofReal c.cost := by
  induction c with
  | nil p =>
    letI : MetricSpace X := chainMetric A
    refine ⟨Path.refl p, ?_⟩
    change eVariationOn (Path.refl p).extend (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal 0
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, eVariationOn.eq_zero_iff]
    intro s hs t ht
    simp [Path.refl_extend]
  | cons L c ih =>
    obtain ⟨η, hη⟩ := ih
    refine ⟨L.path.trans η, (trans_length_le L.path η).trans ?_⟩
    change pathLength A L.path + pathLength A η ≤ ENNReal.ofReal (L.cost + c.cost)
    rw [ENNReal.ofReal_add L.cost_nonneg c.cost_nonneg]
    exact add_le_add (link_length_le L) hη

/-- Every path pays at least its endpoints' chain distance. -/
theorem chainDist_le_pathLength (γ : Path x y) :
    ENNReal.ofReal (chainDist A x y) ≤ pathLength A γ := by
  letI : MetricSpace X := chainMetric A
  have h := eVariationOn.edist_le (⇑γ.extend)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  rw [Path.extend_zero, Path.extend_one, edist_dist] at h
  exact h

/-- Curves with length arbitrarily close to the chain distance. -/
theorem exists_short_path (A : MobiusAtlas.{u, v} X) (x y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Path x y, pathLength A γ < ENNReal.ofReal (chainDist A x y + ε) := by
  obtain ⟨c, hc⟩ := exists_chain_cost_lt A (lt_add_of_pos_right (chainDist A x y) hε)
  obtain ⟨γ, hγ⟩ := exists_path_le_cost c
  exact ⟨γ, hγ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.cost_nonneg).mpr hc)⟩

/-- Compactness of the original topology gives completeness for the chain metric. -/
theorem chainMetric_complete (A : MobiusAtlas.{u, v} X) [CompactSpace X] :
    letI : MetricSpace X := chainMetric A
    CompleteSpace X := by
  letI : MetricSpace X := chainMetric A
  exact completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

end Bolza.ThetaFamily.AtlasMetric.ChainLength

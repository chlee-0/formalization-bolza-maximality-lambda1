/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainDistance
public import Bolza.ThetaFamily.AtlasMetric.ChainBounds

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.ChainMetric

open scoped UpperHalfPlane
open Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainTransition
open ThetaFamily.AtlasMetric.ChainBounds

universe u v
variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
variable (A : MobiusAtlas.{u, v} X)

/-- On the quarter-ball the chain distance is the native chart distance. -/
theorem chainDist_eq_chart_dist (i : A.ι) (w : ℍ) {R : ℝ} (hR : 0 < R)
    (himg : closedBall w R ⊆ range (fun p : A.dom i => A.chart i p))
    {p q : X} (hp : p ∈ chartPreimage A i (ball w (R / 4)))
    (hq : q ∈ chartPreimage A i (ball w (R / 4))) :
    chainDist A p q = dist (A.chart i p) (A.chart i q) := by
  obtain ⟨L, hL⟩ := link_in_chartBall A i w hR himg hp hq
  apply le_antisymm
  · simpa only [Chain.cost, Link.cost, hL, add_zero] using chainDist_le_cost A (.cons L (.nil q))
  · apply le_chainDist A
    intro c
    by_cases hc : c.Stays (chartPreimage A i (closedBall w R))
    · exact chain_inside_lower c i w R hc
    · have hlow := chain_exit_quarter_lower c i w hR himg hp hc
      have hp' : dist (A.chart i p) w < R / 4 := hp.2
      have hq' : dist (A.chart i q) w < R / 4 := hq.2
      have htri := dist_triangle (A.chart i p) w (A.chart i q)
      rw [dist_comm w (A.chart i q)] at htri
      linarith

private theorem end_mem_of_stays {x y : X} (c : Chain A x y) {U : Set X}
    (hx : x ∈ U) (hc : c.Stays U) : y ∈ U := by
  induction c with
  | nil => exact hx
  | cons L c ih =>
    change (∀ s, L.path s ∈ U) ∧ c.Stays U at hc
    apply ih _ hc.2
    simpa only [L.path.target] using hc.1 1

/-- The centered metric balls of radius at most a quarter of the chart radius
are the literal pullbacks of the native balls. -/
theorem centered_ball (i : A.ι) {x : X} (hx : x ∈ A.dom i)
    {R δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R / 4)
    (himg : closedBall (A.chart i x) R ⊆ range (fun p : A.dom i => A.chart i p)) :
    {y | chainDist A x y < δ} = chartPreimage A i (ball (A.chart i x) δ) := by
  have hR : 0 < R := by linarith
  have hxδ : x ∈ chartPreimage A i (ball (A.chart i x) δ) := ⟨hx, mem_ball_self hδ⟩
  ext y
  constructor
  · intro hy
    by_contra h
    have hlow : δ ≤ chainDist A x y := le_chainDist A fun c => by
      have hne : ¬ c.Stays (chartPreimage A i (ball (A.chart i x) δ)) :=
        fun hc => h (end_mem_of_stays A c hxδ hc)
      have hsub := closedBall_subset_closedBall (x := A.chart i x) (show δ ≤ R by linarith)
      simpa only [dist_self, sub_zero] using chain_exit_lower c i (A.chart i x) δ
        (hsub.trans himg) hxδ hne
    exact (show chainDist A x y < δ from hy).not_ge hlow
  · intro hy
    have hxR : x ∈ chartPreimage A i (ball (A.chart i x) (R / 4)) :=
      ⟨hx, mem_ball_self (by positivity)⟩
    have hyR : y ∈ chartPreimage A i (ball (A.chart i x) (R / 4)) :=
      ⟨hy.1, (show dist (A.chart i y) (A.chart i x) < δ from hy.2).trans_le hδR⟩
    change chainDist A x y < δ
    rw [chainDist_eq_chart_dist A i _ hR himg hxR hyR, dist_comm]
    exact hy.2

theorem isOpen_iff_chainDist (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, chainDist A x y < ε → y ∈ U := by
  constructor
  · intro hU x hx
    obtain ⟨i, hi⟩ := A.cover x
    obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A i hi
    let f : A.dom i → ℍ := fun p => A.chart i p
    let V : Set (A.dom i) := Subtype.val ⁻¹' U
    have hopen : IsOpen (f '' V) :=
      (A.isOpenEmbedding_chart i).isOpenMap _ (hU.preimage continuous_subtype_val)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen (f ⟨x, hi⟩) ⟨⟨x, hi⟩, hx, rfl⟩
    let ε := min δ (R / 4)
    have hε : 0 < ε := lt_min hδ (by positivity)
    have he := centered_ball A i hi hε (min_le_right δ (R / 4)) hball
    refine ⟨ε, hε, fun y hy => ?_⟩
    have hy' : y ∈ chartPreimage A i (ball (A.chart i x) ε) := by
      rw [← he]
      exact hy
    obtain ⟨p, hp, heq⟩ := hsub (ball_subset_ball (min_le_left δ (R / 4)) hy'.2)
    have hpy : p = (⟨y, hy'.1⟩ : A.dom i) := (A.isOpenEmbedding_chart i).injective heq
    change p.val ∈ U at hp
    rwa [hpy] at hp
  · intro hU
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := hU x hx
    obtain ⟨i, hi⟩ := A.cover x
    obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A i hi
    let δ := min ε (R / 4)
    have hδ : 0 < δ := lt_min hε (by positivity)
    have he := centered_ball A i hi hδ (min_le_right ε (R / 4)) hball
    refine ⟨_, ?_, isOpen_chartPreimage A i isOpen_ball, ⟨hi, mem_ball_self hδ⟩⟩
    intro y hy
    have hy' : y ∈ {p | chainDist A x p < δ} := by
      rw [he]
      exact hy
    exact hsub y ((show chainDist A x y < δ from hy').trans_le (min_le_left ε (R / 4)))

theorem eq_of_chainDist_zero (x y : X) (h : chainDist A x y = 0) : x = y := by
  obtain ⟨i, hi⟩ := A.cover x
  obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A i hi
  have hpos : 0 < R / 4 := by positivity
  have he := centered_ball A i hi hpos le_rfl hball
  have hy : y ∈ chartPreimage A i (ball (A.chart i x) (R / 4)) := by
    rw [← he]
    change chainDist A x y < R / 4
    rwa [h]
  have hx : x ∈ chartPreimage A i (ball (A.chart i x) (R / 4)) := ⟨hi, mem_ball_self hpos⟩
  have hd := chainDist_eq_chart_dist A i _ hR hball hx hy
  have hxy : (⟨x, hi⟩ : A.dom i) = ⟨y, hy.1⟩ :=
    (A.isOpenEmbedding_chart i).injective (dist_eq_zero.mp (hd.symm.trans h))
  exact congrArg Subtype.val hxy

/-- The chain metric, with its topology definitionally equal to the given topology. -/
@[instance_reducible]
def chainMetric : MetricSpace X :=
  MetricSpace.ofDistTopology (chainDist A) (chainDist_self A) (chainDist_comm A)
    (chainDist_triangle A) (isOpen_iff_chainDist A) (eq_of_chainDist_zero A)

theorem chainMetric_topology : (chainMetric A).toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace X) := rfl

theorem chainMetric_dist (x y : X) :
    letI : MetricSpace X := chainMetric A
    dist x y = chainDist A x y := rfl

/-- A native chart preserves chain distance on a centered metric ball. -/
theorem exists_centered_chart (x : X) :
    ∃ (i : A.ι) (r : ℝ), 0 < r ∧
      (∀ p, chainDist A x p < r → p ∈ A.dom i) ∧
      ∀ p q, chainDist A x p < r → chainDist A x q < r →
        chainDist A p q = dist (A.chart i p) (A.chart i q) := by
  obtain ⟨i, hi⟩ := A.cover x
  obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A i hi
  have hpos : 0 < R / 4 := by positivity
  have he := centered_ball A i hi hpos le_rfl hball
  refine ⟨i, R / 4, hpos, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ chartPreimage A i (ball (A.chart i x) (R / 4)) := by
      rw [← he]
      exact hp
    exact hp'.1
  · intro p q hp hq
    apply chainDist_eq_chart_dist A i _ hR hball
    · rw [← he]
      exact hp
    · rw [← he]
      exact hq

end Bolza.ThetaFamily.AtlasMetric.ChainMetric

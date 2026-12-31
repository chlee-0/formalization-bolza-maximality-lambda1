/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainCharts
public import Bolza.ThetaFamily.AtlasMetric.ChainTransition
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.ChainBounds

open scoped UpperHalfPlane unitInterval
open Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainTransition

universe u v
variable {X : Type u} [TopologicalSpace X] {A : MobiusAtlas.{u, v} X}
variable {x y : X}

private theorem first_exit (g : Path x y) {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K) (hx : x ∈ U)
    (he : ∃ t : unitInterval, g t ∉ U) :
    ∃ t : unitInterval, g t ∉ U ∧ ∀ s : unitInterval, s ≤ t → g s ∈ K := by
  let B := (Icc (0 : ℝ) 1) ∩ g.extend ⁻¹' Uᶜ
  have hB : IsCompact B := isCompact_Icc.inter_right (hU.isClosed_compl.preimage g.continuous_extend)
  obtain ⟨s, hs⟩ := he
  have hsB : (s : ℝ) ∈ B := by
    refine ⟨s.2, ?_⟩
    change g.extend (s : ℝ) ∉ U
    rwa [g.extend_extends' s]
  obtain ⟨b, hb⟩ := hB.exists_isLeast ⟨(s : ℝ), hsB⟩
  have hb0 : 0 < b := by
    apply lt_of_le_of_ne hb.1.1.1
    intro h
    have hn : g.extend b ∉ U := hb.1.2
    exact hn (by rwa [← h, g.extend_zero])
  have hprefix : Ico 0 b ⊆ g.extend ⁻¹' K := by
    intro t ht
    apply hUK
    by_contra hn
    have htB : t ∈ B := ⟨⟨ht.1, ht.2.le.trans hb.1.1.2⟩, hn⟩
    exact ht.2.not_ge (hb.2 htB)
  have hclosed : Icc 0 b ⊆ g.extend ⁻¹' K := by
    rw [← closure_Ico hb0.ne]
    exact closure_minimal hprefix (hK.preimage g.continuous_extend)
  let t : unitInterval := ⟨b, hb.1.1⟩
  refine ⟨t, ?_, fun s hst => ?_⟩
  · have h : g.extend (t : ℝ) ∉ U := hb.1.2
    simpa only [g.extend_extends' t] using h
  · have h := hclosed (show (s : ℝ) ∈ Icc 0 b from ⟨s.2.1, hst⟩)
    change g.extend (s : ℝ) ∈ K at h
    rwa [g.extend_extends' s] at h

/-- A link that reaches the complement of the open chart ball pays the radial deficit. -/
theorem link_exit_lower [T2Space X] (L : Link A x y) (i : A.ι) (w : ℍ) (R : ℝ)
    (himg : closedBall w R ⊆ range (fun p : A.dom i => A.chart i p))
    (hx : x ∈ chartPreimage A i (ball w R))
    (he : ∃ s, L.path s ∉ chartPreimage A i (ball w R)) :
    R - dist (A.chart i x) w ≤ L.cost := by
  have hk := isClosed_chartClosedBall A i w R himg
  obtain ⟨t, ht, hprefix⟩ := first_exit L.path (isOpen_chartPreimage A i isOpen_ball) hk
    (fun _ hp => ⟨hp.1, ball_subset_closedBall hp.2⟩) hx he
  have hboundary : R ≤ dist (A.chart i (L.path t)) w := by
    by_contra! h
    exact ht ⟨(hprefix t le_rfl).1, h⟩
  have hc : (L.sub 0 t).cost ≤ L.cost := by
    rw [Link.cost_sub]
    change L.cost * |0 - (t : ℝ)| ≤ L.cost
    simpa only [zero_sub, abs_neg, abs_of_nonneg t.2.1, mul_one] using
      (mul_le_mul_of_nonneg_left t.2.2 L.cost_nonneg)
  have hdist : dist (A.chart i x) (A.chart i (L.path t)) ≤ L.cost := by
    calc
      _ ≤ (L.sub 0 t).cost := by simpa only [L.path.source] using
        (link_chart_dist_le (L.sub 0 t) i (fun s =>
          (hprefix _ (Icc.convexComb_le (show (0 : unitInterval) ≤ t from t.2.1) s)).1))
      _ ≤ _ := hc
  have htri := dist_triangle (A.chart i (L.path t)) (A.chart i x) w
  rw [dist_comm (A.chart i (L.path t)) (A.chart i x)] at htri
  linarith

/-- The first link reaching the boundary, together with its preceding links, pays the radial deficit. -/
theorem chain_exit_lower [T2Space X] (c : Chain A x y) (i : A.ι) (w : ℍ) (R : ℝ)
    (himg : closedBall w R ⊆ range (fun p : A.dom i => A.chart i p))
    (hx : x ∈ chartPreimage A i (ball w R))
    (he : ¬ c.Stays (chartPreimage A i (ball w R))) :
    R - dist (A.chart i x) w ≤ c.cost := by
  classical
  induction c with
  | nil => exact False.elim (he trivial)
  | @cons p q r L c ih =>
    change ¬ ((∀ s, L.path s ∈ chartPreimage A i (ball w R)) ∧
      c.Stays (chartPreimage A i (ball w R))) at he
    change _ ≤ L.cost + c.cost
    by_cases hL : ∀ s, L.path s ∈ chartPreimage A i (ball w R)
    · have hq : q ∈ chartPreimage A i (ball w R) := by simpa only [L.path.target] using hL 1
      have htail := ih hq (fun h => he ⟨hL, h⟩)
      have hhead := link_chart_dist_le L i (fun s => (hL s).1)
      have htri := dist_triangle (A.chart i q) (A.chart i p) w
      rw [dist_comm (A.chart i q) (A.chart i p)] at htri
      linarith
    · have hhead := link_exit_lower L i w R himg hx (not_forall.mp hL)
      linarith [c.cost_nonneg]

/-- A chain contained in the closed chart ball pays at least the chart distance. -/
theorem chain_inside_lower (c : Chain A x y) (i : A.ι) (w : ℍ) (R : ℝ)
    (hc : c.Stays (chartPreimage A i (closedBall w R))) :
    dist (A.chart i x) (A.chart i y) ≤ c.cost := by
  have hsub : chartPreimage A i (closedBall w R) ⊆ A.dom i := fun _ hp => hp.1
  exact chain_chart_dist_le c i (Chain.Stays.mono c hsub hc)

/-- Leaving the closed chart ball from its quarter-ball costs at least three quarters of the radius. -/
theorem chain_exit_quarter_lower [T2Space X] (c : Chain A x y) (i : A.ι) (w : ℍ)
    {R : ℝ} (hR : 0 < R)
    (himg : closedBall w R ⊆ range (fun p : A.dom i => A.chart i p))
    (hx : x ∈ chartPreimage A i (ball w (R / 4)))
    (hc : ¬ c.Stays (chartPreimage A i (closedBall w R))) :
    R - R / 4 ≤ c.cost := by
  have hsub : chartPreimage A i (ball w R) ⊆ chartPreimage A i (closedBall w R) :=
    fun _ hp => ⟨hp.1, ball_subset_closedBall hp.2⟩
  have he : ¬ c.Stays (chartPreimage A i (ball w R)) :=
    fun ho => hc (Chain.Stays.mono c hsub ho)
  have hx' : dist (A.chart i x) w < R / 4 := hx.2
  have hstart : x ∈ chartPreimage A i (ball w R) := ⟨hx.1, by
    change dist (A.chart i x) w < R
    linarith⟩
  exact (sub_le_sub_left hx'.le R).trans (chain_exit_lower c i w R himg hstart he)

end Bolza.ThetaFamily.AtlasMetric.ChainBounds

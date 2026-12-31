/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainMetric

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.UniformCharts

open scoped UpperHalfPlane
open Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
variable (A : MobiusAtlas.{u, v} X)

/-- The open ball in the chain metric, expressed without installing a metric instance. -/
def atlasBall (x : X) (r : ℝ) : Set X := {y | chainDist A x y < r}

theorem atlasBall_eq_ball (x : X) (r : ℝ) :
    letI : MetricSpace X := chainMetric A
    atlasBall A x r = ball x r := by
  letI : MetricSpace X := chainMetric A
  ext y
  simp only [atlasBall, mem_setOf_eq, Metric.mem_ball, chainMetric_dist A,
    chainDist_comm A y x]

theorem isOpen_atlasBall (x : X) (r : ℝ) : IsOpen (atlasBall A x r) := by
  letI : MetricSpace X := chainMetric A
  rw [atlasBall_eq_ball A]
  exact isOpen_ball

/-- A chart maps a chain-metric ball onto the native ball of the same radius
and preserves its distances. -/
structure BallChart (x : X) (r : ℝ) where
  index : A.ι
  subset_dom : atlasBall A x r ⊆ A.dom index
  bijOn : BijOn (A.chart index) (atlasBall A x r) (ball (A.chart index x) r)
  distance : ∀ p ∈ atlasBall A x r, ∀ q ∈ atlasBall A x r,
    chainDist A p q = dist (A.chart index p) (A.chart index q)

theorem ballChart_of_closedBall (i : A.ι) {x : X} (hx : x ∈ A.dom i)
    {R : ℝ} (hR : 0 < R)
    (himg : closedBall (A.chart i x) R ⊆ range (fun p : A.dom i => A.chart i p)) :
    Nonempty (BallChart A x (R / 4)) := by
  have hr : 0 < R / 4 := by positivity
  have hball : atlasBall A x (R / 4) =
      chartPreimage A i (ball (A.chart i x) (R / 4)) :=
    centered_ball A i hx hr le_rfl himg
  have hsub : ball (A.chart i x) (R / 4) ⊆ closedBall (A.chart i x) R := by
    apply ball_subset_closedBall.trans
    exact closedBall_subset_closedBall (by linarith)
  refine ⟨⟨i, ?_, ?_, ?_⟩⟩
  · rw [hball]
    exact fun _ hp => hp.1
  · rw [hball]
    refine ⟨fun _ hp => hp.2, ?_, ?_⟩
    · intro p hp q hq he
      exact congrArg Subtype.val ((A.isOpenEmbedding_chart i).injective
        (show A.chart i (⟨p, hp.1⟩ : A.dom i) =
          A.chart i (⟨q, hq.1⟩ : A.dom i) from he))
    · intro w hw
      obtain ⟨p, hp⟩ := himg (hsub hw)
      change A.chart i p.val = w at hp
      refine ⟨p.val, ⟨p.property, ?_⟩, hp⟩
      rwa [hp]
  · rw [hball]
    exact fun _ hp _ hq => chainDist_eq_chart_dist A i _ hR himg hp hq

theorem exists_ballChart (x : X) : ∃ r > 0, Nonempty (BallChart A x r) := by
  obtain ⟨i, hi⟩ := A.cover x
  obtain ⟨R, hR, himg⟩ := exists_chartClosedBall A i hi
  exact ⟨R / 4, by positivity, ballChart_of_closedBall A i hi hR himg⟩

/-- Recenter a chart on any smaller ball that fits inside it. -/
theorem recenter {x : X} {R : ℝ} (c : BallChart A x R) {y : X} {r : ℝ}
    (hy : y ∈ atlasBall A x R) (hr : chainDist A x y + r ≤ R) :
    Nonempty (BallChart A y r) := by
  have hsub : atlasBall A y r ⊆ atlasBall A x R := by
    intro p hp
    have h := chainDist_triangle A x y p
    change chainDist A y p < r at hp
    change chainDist A x p < R
    linarith
  refine ⟨⟨c.index, hsub.trans c.subset_dom, ⟨?_, c.bijOn.injOn.mono hsub, ?_⟩, ?_⟩⟩
  · intro p hp
    apply Metric.mem_ball.mpr
    rw [dist_comm, ← c.distance y hy p (hsub hp)]
    exact hp
  · intro w hw
    have hw' : w ∈ ball (A.chart c.index x) R := by
      have h := dist_triangle w (A.chart c.index y) (A.chart c.index x)
      rw [dist_comm (A.chart c.index y), ← c.distance x ?_ y hy] at h
      · have hw' := Metric.mem_ball.mp hw
        apply Metric.mem_ball.mpr
        linarith
      · change chainDist A x x < R
        have hy' : chainDist A x y < R := hy
        rw [chainDist_self]
        exact (le_chainDist A fun k => k.cost_nonneg).trans_lt hy'
    obtain ⟨p, hp, hpw⟩ := c.bijOn.surjOn hw'
    refine ⟨p, ?_, hpw⟩
    change chainDist A y p < r
    rw [c.distance y hy p hp, hpw, dist_comm]
    exact Metric.mem_ball.mp hw
  · exact fun p hp q hq => c.distance p (hsub hp) q (hsub hq)

/-- Compactness gives one continuation radius for all points of the atlas. -/
theorem exists_uniform_ballChart [CompactSpace X] :
    ∃ r > 0, ∀ x, Nonempty (BallChart A x r) := by
  classical
  choose R hR hc using exists_ballChart A
  let U : X → Set X := fun x => atlasBall A x (R x / 2)
  have hcov : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    change chainDist A x x < R x / 2
    rw [chainDist_self]
    exact half_pos (hR x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => isOpen_atlasBall A x _) hcov
  have hFne : F.Nonempty := by
    let x : X := Classical.choice inferInstance
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨y, hy⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image F R hFne
  refine ⟨R z / 2, half_pos (hR z), fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  obtain ⟨c⟩ := hc y
  have hxy' : chainDist A y x < R y / 2 := hxy
  exact recenter A c (show x ∈ atlasBall A y (R y) by
    change chainDist A y x < R y
    linarith [hR y]) (by linarith [hmin y hy])

end Bolza.ThetaFamily.Developing.UniformCharts

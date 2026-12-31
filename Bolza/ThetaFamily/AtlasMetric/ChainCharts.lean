/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.Chain
import Bolza.ThetaFamily.AtlasMetric.NativeSegment

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.ChainCharts

open scoped UpperHalfPlane unitInterval
open Filter Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain

universe u v
variable {X : Type u} [TopologicalSpace X] (A : MobiusAtlas.{u, v} X)

/-- Pullback in the domain of the chart. -/
def chartPreimage (i : A.ι) (V : Set ℍ) : Set X :=
  {p | p ∈ A.dom i ∧ A.chart i p ∈ V}

theorem isOpen_chartPreimage (i : A.ι) {V : Set ℍ} (hV : IsOpen V) :
    IsOpen (chartPreimage A i V) := by
  have he : chartPreimage A i V =
      Subtype.val '' ((fun p : A.dom i => A.chart i p) ⁻¹' V) := by
    ext p
    constructor
    · rintro ⟨hp, hv⟩
      exact ⟨⟨p, hp⟩, hv, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
  rw [he]
  exact (A.isOpen_dom i).isOpenMap_subtype_val _ (hV.preimage (A.isOpenEmbedding_chart i).continuous)

theorem isClosed_chartClosedBall [T2Space X] (i : A.ι) (w : ℍ) (R : ℝ)
    (hR : closedBall w R ⊆ range (fun p : A.dom i => A.chart i p)) :
    IsClosed (chartPreimage A i (closedBall w R)) := by
  let f : A.dom i → ℍ := fun p => A.chart i p
  have hc : IsCompact (f ⁻¹' closedBall w R) := by
    apply (A.isOpenEmbedding_chart i).isEmbedding.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, inter_eq_self_of_subset_left hR]
    exact isCompact_closedBall _ _
  have he : chartPreimage A i (closedBall w R) = Subtype.val '' (f ⁻¹' closedBall w R) := by
    ext p
    constructor
    · rintro ⟨hp, hv⟩
      exact ⟨⟨p, hp⟩, hv, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
  rw [he]
  exact (hc.image continuous_subtype_val).isClosed

theorem exists_chartClosedBall (i : A.ι) {x : X} (hx : x ∈ A.dom i) :
    ∃ R > 0, closedBall (A.chart i x) R ⊆ range (fun p : A.dom i => A.chart i p) :=
  Metric.nhds_basis_closedBall.mem_iff.mp
    ((A.isOpenEmbedding_chart i).isOpen_range.mem_nhds ⟨⟨x, hx⟩, rfl⟩)

/-- Any native segment that fits in the chart image defines a link. -/
theorem link_of_segment (i : A.ι) {p q : X} (hp : p ∈ A.dom i) (hq : q ∈ A.dom i)
    (g : Path (A.chart i p) (A.chart i q))
    (hg : ∀ s t : unitInterval, dist (g s) (g t) =
      dist (A.chart i p) (A.chart i q) * |(s : ℝ) - t|)
    (himg : ∀ s, g s ∈ range (fun w : A.dom i => A.chart i w)) :
    ∃ L : Link A p q, L.index = i := by
  classical
  let f : A.dom i → ℍ := fun w => A.chart i w
  let lift : unitInterval → A.dom i := fun s => (himg s).choose
  have hlift (s : unitInterval) : f (lift s) = g s := (himg s).choose_spec
  have he := (A.isOpenEmbedding_chart i).isEmbedding
  have hc : Continuous lift := he.continuous_iff.mpr (by
    have hfg : f ∘ lift = ⇑g := funext hlift
    rw [hfg]
    exact g.continuous)
  have h0 : lift 0 = ⟨p, hp⟩ := he.injective ((hlift 0).trans g.source)
  have h1 : lift 1 = ⟨q, hq⟩ := he.injective ((hlift 1).trans g.target)
  refine ⟨{
    index := i
    path := {
      toFun := fun s => (lift s).val
      continuous_toFun := continuous_subtype_val.comp hc
      source' := congrArg Subtype.val h0
      target' := congrArg Subtype.val h1 }
    mem_dom := fun s => (lift s).property
    dist_path := fun s t => ?_ }, rfl⟩
  change dist (f (lift s)) (f (lift t)) = _
  rw [hlift, hlift, hg]

/-- Points in the quarter-ball are joined by one segment in the chart image. -/
theorem link_in_chartBall (i : A.ι) (w : ℍ) {R : ℝ} (hR : 0 < R)
    (himg : closedBall w R ⊆ range (fun p : A.dom i => A.chart i p))
    {p q : X} (hp : p ∈ chartPreimage A i (ball w (R / 4)))
    (hq : q ∈ chartPreimage A i (ball w (R / 4))) :
    ∃ L : Link A p q, L.index = i := by
  obtain ⟨g, hg⟩ := NativeSegment.exists_segment (A.chart i p) (A.chart i q)
  apply link_of_segment A i hp.1 hq.1 g hg
  intro s
  apply himg
  have hs : dist (g s) (A.chart i p) ≤ dist (A.chart i p) (A.chart i q) := by
    have hs₀ := hg s 0
    change dist (g s) (g 0) = dist (A.chart i p) (A.chart i q) * |(s : ℝ) - 0| at hs₀
    rw [g.source, sub_zero, abs_of_nonneg s.2.1] at hs₀
    rw [hs₀]
    exact mul_le_of_le_one_right dist_nonneg s.2.2
  have hp' : dist (A.chart i p) w < R / 4 := hp.2
  have hq' : dist (A.chart i q) w < R / 4 := hq.2
  have hpq := dist_triangle (A.chart i p) w (A.chart i q)
  rw [dist_comm w] at hpq
  change dist (g s) w ≤ R
  linarith [dist_triangle (g s) (A.chart i p) w]

end Bolza.ThetaFamily.AtlasMetric.ChainCharts

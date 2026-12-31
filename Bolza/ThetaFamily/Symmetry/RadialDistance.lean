/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.NativeSegment
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.RadialDistance

open scoped UpperHalfPlane unitInterval
open Filter Set Topology Metric

private theorem local_radial_eq {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f g : X → ℍ} (hf : Continuous f) (hg : Continuous g) (M : ι → ℍ ≃ᵢ ℍ)
    (hM : ∀ x, ∃ i, g x = M i (f x)) (x : X) :
    ∀ᶠ y in 𝓝 x, dist (g x) (g y) = dist (f x) (f y) := by
  let J := {i : ι // g x ≠ M i (f x)}
  let V : Set X := ⋂ i : J, {y | g y ≠ M i.val (f y)}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun hg ((M i.val).continuous.comp hf)
  have hxV : x ∈ V := mem_iInter.mpr fun i => i.property
  filter_upwards [hV.mem_nhds hxV] with y hy
  obtain ⟨i, hi⟩ := hM y
  have hx : g x = M i (f x) := by
    by_contra hn
    exact (mem_iInter.mp hy (⟨i, hn⟩ : J)) hi
  rw [hx, hi, (M i).dist_eq]

/-- A radial speed bound in a neighborhood of every parameter suffices
to bound the endpoint distance, including at changes of piece. -/
private theorem endpoints_le {Y : Type*} [PseudoMetricSpace Y] (g : unitInterval → Y)
    (hg : Continuous g) (L : ℝ)
    (hlocal : ∀ s : unitInterval, ∀ᶠ t in 𝓝 s,
      dist (g s) (g t) ≤ L * |(s : ℝ) - t|) :
    dist (g 0) (g 1) ≤ L := by
  let S : Set unitInterval := {t | dist (g 0) (g t) ≤ L * (t : ℝ)}
  have hS : IsClosed S := isClosed_le (continuous_const.dist hg)
    (continuous_const.mul continuous_subtype_val)
  have h0 : (0 : unitInterval) ∈ S := by simp [S]
  obtain ⟨s, hs⟩ := hS.isCompact.exists_isGreatest ⟨0, h0⟩
  have he : s = 1 := by
    by_contra hn
    have hslt : (s : ℝ) < 1 :=
      lt_of_le_of_ne s.property.2 fun h => hn (Subtype.ext h)
    obtain ⟨δ, hδ, hnδ⟩ := Metric.mem_nhds_iff.mp (hlocal s)
    let t : unitInterval := ⟨min 1 ((s : ℝ) + δ / 2),
      le_min zero_le_one (by linarith [s.property.1]), min_le_left _ _⟩
    have hst : (s : ℝ) < t := lt_min hslt (by linarith)
    have htδ : t ∈ ball s δ := by
      change dist (t : ℝ) (s : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst.le)]
      change min 1 ((s : ℝ) + δ / 2) - s < δ
      linarith [min_le_right 1 ((s : ℝ) + δ / 2)]
    have hstep := hnδ htδ
    change dist (g s) (g t) ≤ L * |(s : ℝ) - t| at hstep
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst.le)] at hstep
    have h₁ : dist (g 0) (g s) ≤ L * (s : ℝ) := hs.1
    have htS : t ∈ S := by
      change dist (g 0) (g t) ≤ L * (t : ℝ)
      linarith only [dist_triangle (g 0) (g s) (g t), h₁, hstep]
    exact hst.not_ge (hs.2 htS)
  have h₁ : dist (g 0) (g s) ≤ L * (s : ℝ) := hs.1
  simpa [he] using h₁

private theorem short_segment_in_range {X : Type*} [TopologicalSpace X] {f : X → ℍ}
    (hf : IsOpenEmbedding f) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, ∃ γ : Path (f p) (f q),
        (∀ s, γ s ∈ range f) ∧
        ∀ s t : unitInterval, dist (γ s) (γ t) = dist (f p) (f q) * |(s : ℝ) - t| := by
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hf.isOpen_range (f x) (mem_range_self x)
  let U := f ⁻¹' ball (f x) (R / 4)
  refine ⟨U, isOpen_ball.preimage hf.continuous, mem_ball_self (by positivity),
    fun p hp q hq => ?_⟩
  obtain ⟨γ, hγ⟩ := ThetaFamily.AtlasMetric.NativeSegment.exists_segment (f p) (f q)
  refine ⟨γ, fun s => hsub ?_, hγ⟩
  have hs := hγ s 0
  rw [γ.source] at hs
  change dist (γ s) (f p) = dist (f p) (f q) * |(s : ℝ) - 0| at hs
  rw [sub_zero, abs_of_nonneg s.property.1] at hs
  have hsp : dist (γ s) (f p) ≤ dist (f p) (f q) := by
    rw [hs]
    exact mul_le_of_le_one_right dist_nonneg s.property.2
  have hp' : dist (f p) (f x) < R / 4 := hp
  have hq' : dist (f q) (f x) < R / 4 := hq
  have hpq := dist_triangle (f p) (f x) (f q)
  rw [dist_comm (f x) (f q)] at hpq
  change dist (γ s) (f x) < R
  linarith [dist_triangle (γ s) (f p) (f x)]

/-- A continuous choice among finitely many native isometries does not
increase distance on a sufficiently small chart neighborhood. -/
theorem exists_local_dist_le {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {f g : X → ℍ} (hf : IsOpenEmbedding f) (hg : Continuous g)
    (M : ι → ℍ ≃ᵢ ℍ) (hM : ∀ x, ∃ i, g x = M i (f x)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, dist (g p) (g q) ≤ dist (f p) (f q) := by
  obtain ⟨U, hU, hx, hseg⟩ := short_segment_in_range hf x
  refine ⟨U, hU, hx, fun p hp q hq => ?_⟩
  obtain ⟨γ, hγ, hd⟩ := hseg p hp q hq
  let lift : unitInterval → X := fun s => (hγ s).choose
  have hlift (s : unitInterval) : f (lift s) = γ s := (hγ s).choose_spec
  have hc : Continuous lift := hf.isEmbedding.continuous_iff.mpr (by
    have h : f ∘ lift = ⇑γ := funext hlift
    rw [h]
    exact γ.continuous)
  have h0 : lift 0 = p := hf.injective ((hlift 0).trans γ.source)
  have h1 : lift 1 = q := hf.injective ((hlift 1).trans γ.target)
  have h := endpoints_le (g ∘ lift) (hg.comp hc) (dist (f p) (f q)) (fun s => by
    have hloc := hc.continuousAt.eventually (local_radial_eq hf.continuous hg M hM (lift s))
    filter_upwards [hloc] with t ht
    change dist (g (lift s)) (g (lift t)) ≤ _
    change dist (g (lift s)) (g (lift t)) = dist (f (lift s)) (f (lift t)) at ht
    rw [ht, hlift, hlift, hd])
  simpa only [Function.comp_apply, h0, h1] using h

end Bolza.ThetaFamily.Symmetry.RadialDistance

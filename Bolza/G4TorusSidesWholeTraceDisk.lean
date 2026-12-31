/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesLocalStraightening
public import Bolza.G4TorusSidesChordClip
import all Bolza.G4TorusSidesSurfaceTraceDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesWholeTraceDisk

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim G4TorusSidesDiskScale G4TorusSidesRoundChart
open G4TorusSidesLocalStraightening G4TorusSidesChordClip
open G4TorusSidesSurfaceTraceDisk (near_chart_in_disk)

private theorem exists_radius_in_chart {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ}
    (hf : IsOpenEmbedding f) {S : Set Y} (hS : IsOpen S)
    {a b : ℂ} (ha : a ∈ Rim) (hb : b ∈ Rim)
    (u : unitInterval) (hu : (Path.segment a b) u ∈ f '' S)
    (hub : (Path.segment a b) u ∈ ball (0 : ℂ) 1) :
    ∃ r : ℝ, 0 < r ∧ closedBall ((Path.segment a b) u) r ⊆ f '' S ∧
      r ≤ dist ((Path.segment a b) 0) ((Path.segment a b) u) ∧
      r ≤ dist ((Path.segment a b) 1) ((Path.segment a b) u) := by
  let q := Path.segment a b
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hf.isOpenMap S hS).mem_nhds hu)
  have ha' : a ≠ q u := by
    intro he
    have hz : a ∈ ball (0 : ℂ) 1 := he.symm ▸ hub
    have hlt := mem_ball.mp hz
    rw [mem_sphere.mp ha] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  have hb' : b ≠ q u := by
    intro he
    have hz : b ∈ ball (0 : ℂ) 1 := he.symm ▸ hub
    have hlt := mem_ball.mp hz
    rw [mem_sphere.mp hb] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  have h₀ : 0 < dist (q 0) (q u) := by rw [q.source]; exact dist_pos.mpr ha'
  have h₁ : 0 < dist (q 1) (q u) := by rw [q.target]; exact dist_pos.mpr hb'
  let r := min (ε / 2) (min (dist (q 0) (q u)) (dist (q 1) (q u)))
  refine ⟨r, lt_min (half_pos hε) (lt_min h₀ h₁), ?_,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  intro w hw
  exact hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε))))

/-- At every point of an embedded loop, arbitrarily small closed
coordinate disks meet the entire trace in one full crosscut. -/
theorem exists_full_trace_disk {X : Surface} {x z : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hz : z ∈ range p)
    {O : Set X.carrier} (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ (A : Set X.carrier) (D : Disk ≃ₜ A) (a b : ℂ) (v : Path a b)
      (hv : v.IsCrosscut (ball (0 : ℂ) 1)), z ∈ interior A ∧ A ⊆ O ∧
        range p ∩ A =
          range (fun t : unitInterval => (D ⟨v t, cut_subset_disk hv (mem_range_self t)⟩).val) := by
  obtain ⟨W, f, a, b, hW, hzW, hf, hfb, ha, hb, hne, htrace⟩ :=
    exists_local_straight_chart p hp hz
  let zW : W := ⟨z, hzW⟩
  let q := Path.segment a b
  obtain ⟨u, hu⟩ := (htrace zW).mp hz
  let S := (Subtype.val : W → X.carrier) ⁻¹' O
  have hS : IsOpen S := hO.preimage continuous_subtypeVal
  have huS : q u ∈ f '' S := ⟨zW, hzO, hu.symm⟩
  have huBall : q u ∈ ball (0 : ℂ) 1 := hfb ⟨zW, hu.symm⟩
  obtain ⟨r, hr, hB, h₀, h₁⟩ := exists_radius_in_chart hf hS ha hb u huS huBall
  obtain ⟨s, t, _, _, hc, hq⟩ := exists_full_chord_clip hne u hr h₀ h₁
  have hD : closedBall (q u) r ⊆ range f := hB.trans (image_subset_range _ _)
  let R := pullDisk hf hr hD
  let F (w : Disk) : X.carrier := (R w).val.val
  have hF : IsEmbedding F :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp R.isEmbedding)
  let D := hF.toHomeomorph
  let v := (q.subpath s t).map (diskScale (q u) hr).symm.continuous
  have hv : v.IsCrosscut (ball (0 : ℂ) 1) := normalized_crosscut hr _ hc
  let cv (j : unitInterval) : Disk := ⟨v j, cut_subset_disk hv (mem_range_self j)⟩
  have hcoord (j : unitInterval) : f (R (cv j)).val = (q.subpath s t) j :=
    (pullDisk_coordinates hf hr hD (cv j)).trans
      ((diskScale (q u) hr).apply_symm_apply ((q.subpath s t) j))
  let N := Subtype.val '' (f ⁻¹' ball (q u) r)
  have hN : IsOpen N := hW.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_ball.preimage hf.continuous)
  have hzB : f zW ∈ ball (q u) r := by
    rw [← hu]
    exact mem_ball_self hr
  have hzN : z ∈ N := ⟨zW, hzB, rfl⟩
  have hzInt : z ∈ interior (range F) :=
    interior_maximal (near_chart_in_disk hf hr hD) hN hzN
  refine ⟨range F, D, _, _, v, hv, hzInt, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨y, hy, he⟩ := hB (R w).property
    change (R w).val.val ∈ O
    rw [← hf.injective he]
    exact hy
  · apply Subset.antisymm
    · rintro _ ⟨hw, ⟨w, rfl⟩⟩
      have hmem : f (R w).val ∈ range (q.subpath s t) := by
        rw [hq]
        exact ⟨(htrace (R w).val).mp hw, (R w).property⟩
      obtain ⟨j, hj⟩ := hmem
      have he := hf.injective ((hcoord j).trans hj)
      exact ⟨j, congrArg (fun y : W => y.val) he⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨(htrace (R (cv j)).val).mpr ?_, mem_range_self (cv j)⟩
      have hj : (q.subpath s t) j ∈ range (q.subpath s t) := mem_range_self j
      rw [hq] at hj
      change f (R (cv j)).val ∈ range q
      rw [hcoord j]
      exact hj.1

end Bolza.G4TorusSidesWholeTraceDisk

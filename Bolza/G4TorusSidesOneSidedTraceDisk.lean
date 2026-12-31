/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesLocalStraightening
public import Bolza.G4TorusSidesChordClip
import all Bolza.G4TorusSidesWholeTraceDisk
import all Bolza.G4TorusSidesSurfaceTraceDisk
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesOneSidedTraceDisk

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim G4TorusSidesDiskScale G4TorusSidesRoundChart
open G4TorusSidesChordClip
open G4TorusSidesWholeTraceDisk (exists_radius_in_chart)
open G4TorusSidesSurfaceTraceDisk (near_chart_in_disk)

private theorem scaled_height (ℓ : ℂ →L[ℝ] ℝ) (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    ℓ (diskScale z hr w) = r * ℓ w + ℓ z := by
  change ℓ ((r : ℂ) * w + z) = _
  simp only [← Complex.real_smul, map_add, map_smul, smul_eq_mul]

/-- Clip a straight trace in a prescribed chart, retaining the closed
side containing the fixed trace and the location of the central contact. -/
theorem exists_one_sided_trace_disk {X : Surface} {K L W O : Set X.carrier} {z : X.carrier}
    (hW : IsOpen W) (hzW : z ∈ W) (hzK : z ∈ K) (hO : IsOpen O) (hzO : z ∈ O)
    (f : W → ℂ) (hf : IsOpenEmbedding f) (hfB : range f ⊆ ball (0 : ℂ) 1)
    {a b : ℂ} (ha : a ∈ Rim) (hb : b ∈ Rim) (hab : a ≠ b)
    (htrace : ∀ w : W, w.val ∈ K ↔ f w ∈ range (Path.segment a b))
    (ℓ : ℂ →L[ℝ] ℝ) (c : ℝ) (h₀ : ℓ a = c) (h₁ : ℓ b = c)
    (hside : ∀ w : W, w.val ∈ L → ℓ (f w) ≤ c) :
    ∃ (A : Set X.carrier) (D : Disk ≃ₜ A) (a' b' : ℂ) (v : Path a' b')
      (hv : v.IsCrosscut (ball (0 : ℂ) 1)),
      A ⊆ O ∧ z ∈ interior A ∧ (D ⟨0, mem_closedBall_self zero_le_one⟩).val = z ∧
      K ∩ A = range (fun t : unitInterval => (D ⟨v t, cut_subset_disk hv (mem_range_self t)⟩).val) ∧
      ℓ a' = 0 ∧ ℓ b' = 0 ∧ ∀ w : Disk, (D w).val ∈ L → ℓ w.val ≤ 0 := by
  let zW : W := ⟨z, hzW⟩
  let q := Path.segment a b
  have hline (j : unitInterval) : ℓ (q j) = c := by
    change ℓ ((Path.segment a b) j) = c
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, h₀, h₁]
    change (1 - j.val) * c + j.val * c = c
    ring
  obtain ⟨u, hu⟩ := (htrace zW).mp hzK
  let S := (Subtype.val : W → X.carrier) ⁻¹' O
  have hS : IsOpen S := hO.preimage continuous_subtypeVal
  have huS : q u ∈ f '' S := ⟨zW, hzO, hu.symm⟩
  have huB : q u ∈ ball (0 : ℂ) 1 := hfB ⟨zW, hu.symm⟩
  obtain ⟨r, hr, hB, hleft, hright⟩ := exists_radius_in_chart hf hS ha hb u huS huB
  obtain ⟨s, t, _, _, hc, hq⟩ := exists_full_chord_clip hab u hr hleft hright
  have hD : closedBall (q u) r ⊆ range f := hB.trans (image_subset_range _ _)
  let R := pullDisk hf hr hD
  let F (w : Disk) : X.carrier := (R w).val.val
  have hF : IsEmbedding F :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp R.isEmbedding)
  let D := hF.toHomeomorph
  let e := diskScale (q u) hr
  let v := (q.subpath s t).map e.symm.continuous
  have hv : v.IsCrosscut (ball (0 : ℂ) 1) := normalized_crosscut hr _ hc
  let cv (j : unitInterval) : Disk := ⟨v j, cut_subset_disk hv (mem_range_self j)⟩
  have hcoord (j : unitInterval) : f (R (cv j)).val = (q.subpath s t) j :=
    (pullDisk_coordinates hf hr hD (cv j)).trans (e.apply_symm_apply ((q.subpath s t) j))
  have hnorm (w : ℂ) : ℓ (e w) = r * ℓ w + c := by
    change ℓ (diskScale (q u) hr w) = r * ℓ w + c
    rw [scaled_height, hline]
  have hend (j : unitInterval) : ℓ (e.symm (q j)) = 0 := by
    have he := hnorm (e.symm (q j))
    rw [e.apply_symm_apply, hline] at he
    exact (mul_eq_zero.mp (show r * ℓ (e.symm (q j)) = 0 by linarith only [he])).resolve_left hr.ne'
  let N := Subtype.val '' (f ⁻¹' ball (q u) r)
  have hN : IsOpen N :=
    hW.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_ball.preimage hf.continuous)
  have hzN : z ∈ N := by
    refine ⟨zW, ?_, rfl⟩
    change f zW ∈ ball (q u) r
    rw [← hu]
    exact mem_ball_self hr
  have hzInt : z ∈ interior (range F) :=
    interior_maximal (near_chart_in_disk hf hr hD) hN hzN
  refine ⟨range F, D, _, _, v, hv, ?_, hzInt, ?_, ?_, hend s, hend t, ?_⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨j, hj, he⟩ := hB (R w).property
    change (R w).val.val ∈ O
    rw [← hf.injective he]
    exact hj
  · let w : Disk := ⟨0, mem_closedBall_self zero_le_one⟩
    have hw := pullDisk_coordinates hf hr hD w
    have hzero : e w.val = q u := by
      change (r : ℂ) * 0 + q u = q u
      rw [mul_zero, zero_add]
    exact congrArg (fun j : W => j.val) (hf.injective (hw.trans (hzero.trans hu)))
  · apply Subset.antisymm
    · rintro _ ⟨hw, ⟨w, rfl⟩⟩
      have hmem : f (R w).val ∈ range (q.subpath s t) := by
        rw [hq]
        exact ⟨(htrace (R w).val).mp hw, (R w).property⟩
      obtain ⟨j, hj⟩ := hmem
      have he := hf.injective ((hcoord j).trans hj)
      exact ⟨j, congrArg (fun j' : W => j'.val) he⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨(htrace (R (cv j)).val).mpr ?_, mem_range_self (cv j)⟩
      change f (R (cv j)).val ∈ range q
      rw [hcoord]
      have hj : (q.subpath s t) j ∈ range (q.subpath s t) := mem_range_self j
      rw [hq] at hj
      exact hj.1
  · intro w hL
    have hs := hside (R w).val hL
    rw [pullDisk_coordinates hf hr hD, hnorm] at hs
    exact nonpos_of_mul_nonpos_left (by linarith only [hs]) hr

end Bolza.G4TorusSidesOneSidedTraceDisk

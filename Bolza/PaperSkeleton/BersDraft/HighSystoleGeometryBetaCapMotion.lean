/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapHalfTurn
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapMotion

open Set Metric Topology Filter
open HighSystoleGeometryBetaCapHalfTurn

/-- A homeomorphism supported in the open set, with a radial isometry
germ from the source center to the target center. -/
def CapMotion (U : Set ℂ) (x y : ℂ) : Prop :=
  ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧ H x = y ∧
    (∀ᶠ z in 𝓝 x, dist (H z) y = dist z x) ∧ ∀ z ∉ K, H z = z

private theorem motion_refl (U : Set ℂ) (x : ℂ) : CapMotion U x x :=
  ⟨Homeomorph.refl ℂ, ∅, isCompact_empty, empty_subset _, rfl,
    Eventually.of_forall (fun _ => rfl), fun _ _ => rfl⟩

private theorem motion_trans {U : Set ℂ} {x y z : ℂ}
    (h : CapMotion U x y) (k : CapMotion U y z) : CapMotion U x z := by
  obtain ⟨H, A, hA, hAU, hxy, hdist, hfix⟩ := h
  obtain ⟨K, B, hB, hBU, hyz, kdist, kfix⟩ := k
  have ht : Tendsto H (𝓝 x) (𝓝 y) := by
    rw [← hxy]
    exact H.continuous.continuousAt.tendsto
  refine ⟨H.trans K, A ∪ B, hA.union hB, union_subset hAU hBU, ?_, ?_, ?_⟩
  · change K (H x) = z
    rw [hxy, hyz]
  · filter_upwards [hdist, ht.eventually kdist] with p hp hK
    exact hK.trans hp
  · intro p hp
    change K (H p) = p
    rw [hfix p (fun hm => hp (Or.inl hm)), kfix p (fun hm => hp (Or.inr hm))]

private theorem motion_symm {U : Set ℂ} {x y : ℂ} (h : CapMotion U x y) :
    CapMotion U y x := by
  obtain ⟨H, A, hA, hAU, hxy, hdist, hfix⟩ := h
  have hyx : H.symm y = x := H.symm_apply_eq.mpr hxy.symm
  have ht : Tendsto H.symm (𝓝 y) (𝓝 x) := by
    rw [← hyx]
    exact H.symm.continuous.continuousAt.tendsto
  refine ⟨H.symm, A, hA, hAU, hyx, ?_, ?_⟩
  · filter_upwards [ht.eventually hdist] with p hp
    rw [H.apply_symm_apply] at hp
    exact hp.symm
  · intro p hp
    exact H.symm_apply_eq.mpr (hfix p hp).symm

private theorem nearby_motion_in {U : Set ℂ} {x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : ball x r ⊆ U) (hxy : y ∈ ball x (r / 2 / 2)) : CapMotion U x y := by
  have hd : dist x y < r / 2 / 2 := by rw [dist_comm]; exact hxy
  obtain ⟨H, h, hg, hf⟩ := exists_nearby_cap_move x y (half_pos hr) hd
  exact ⟨H, closedBall x (r / 2), isCompact_closedBall _ _,
    (closedBall_subset_ball (half_lt_self hr)).trans hb,
    h, hg, fun z hz => hf z (fun hball => hz (ball_subset_closedBall hball))⟩

/-- The local cap moves have one orbit in a preconnected open region.
A finite composition of them still preserves the radius near the
marked center. -/
theorem capMotion_of_isPreconnected {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : CapMotion U x y := by
  let A : Set ℂ := {p ∈ U | CapMotion U x p}
  let B : Set ℂ := {p ∈ U | ¬ CapMotion U x p}
  have hA : IsOpen A := Metric.isOpen_iff.mpr fun p hp => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho p hp.1
    refine ⟨r / 2 / 2, half_pos (half_pos hr), fun q hq => ?_⟩
    exact ⟨hb ((ball_subset_ball (by linarith only [hr])) hq),
      motion_trans hp.2 (nearby_motion_in hr hb hq)⟩
  have hB : IsOpen B := Metric.isOpen_iff.mpr fun p hp => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho p hp.1
    refine ⟨r / 2 / 2, half_pos (half_pos hr), fun q hq => ?_⟩
    exact ⟨hb ((ball_subset_ball (by linarith only [hr])) hq), fun hq' =>
      hp.2 (motion_trans hq' (motion_symm (nearby_motion_in hr hb hq)))⟩
  have hdis : Disjoint A B := disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  have hcover : U ⊆ A ∪ B := by
    intro p hp
    by_cases hm : CapMotion U x p
    · exact Or.inl ⟨hp, hm⟩
    · exact Or.inr ⟨hp, hm⟩
  rcases hc.subset_or_subset hA hB hdis hcover with h | h
  · exact (h hy).2
  · exact ((h hx).2 (motion_refl U x)).elim

/-- A radial isometry germ carries every sufficiently small closed
disk around the source center to the disk of the same radius at the
target center. -/
theorem exists_small_disk_images {x y : ℂ} (H : ℂ ≃ₜ ℂ) (hxy : H x = y)
    (h : ∀ᶠ z in 𝓝 x, dist (H z) y = dist z x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, r < δ → H '' closedBall x r = closedBall y r := by
  obtain ⟨a, ha, ha'⟩ := Metric.mem_nhds_iff.mp h
  have hyx : H.symm y = x := H.symm_apply_eq.mpr hxy.symm
  have hball : ball x a ∈ 𝓝 (H.symm y) := by rw [hyx]; exact Metric.ball_mem_nhds x ha
  have hc : H.symm ⁻¹' ball x a ∈ 𝓝 y :=
    (H.symm.continuous.continuousAt : ContinuousAt H.symm y).preimage_mem_nhds hball
  obtain ⟨b, hb, hb'⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨min a b, lt_min ha hb, fun r hr => ?_⟩
  have hra : r < a := hr.trans_le (min_le_left _ _)
  have hrb : r < b := hr.trans_le (min_le_right _ _)
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have he : dist (H z) y = dist z x := ha' (closedBall_subset_ball hra hz)
    exact mem_closedBall.mpr (he.trans_le (mem_closedBall.mp hz))
  · intro hp
    have hz : H.symm p ∈ ball x a := hb' (closedBall_subset_ball hrb hp)
    have he : dist (H (H.symm p)) y = dist (H.symm p) x := ha' hz
    rw [H.apply_symm_apply] at he
    exact ⟨H.symm p, mem_closedBall.mpr (he.symm.trans_le (mem_closedBall.mp hp)),
      H.apply_symm_apply p⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapMotion

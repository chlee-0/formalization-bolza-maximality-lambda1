/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.DistortionSubdivision

open scoped unitInterval
open Set Filter Topology

private theorem endpoints_of_closed_cover_real {ι Y : Type*} [Finite ι] [PseudoMetricSpace Y]
    (f : ℝ → Y) (hf : Continuous f) (C : ℝ) (S : ι → Set ℝ)
    (hS : ∀ i, IsClosed (S i)) (hcover : Icc 0 1 ⊆ ⋃ i, S i)
    (hle : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, dist (f s) (f t) ≤ C * |s - t|) :
    dist (f 1) (f 0) ≤ C := by
  let T : Set ℝ := {t | dist (f t) (f 0) ≤ C * t}
  have hclosed : IsClosed T :=
    isClosed_le (hf.dist continuous_const) (continuous_const.mul continuous_id)
  have h0 : (0 : ℝ) ∈ T := by simp [T]
  have h1 : (1 : ℝ) ∈ T := by
    apply (hclosed.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt h0 zero_le_one
    rintro s ⟨hs, hs0, hs1⟩
    have hnear : ∀ᶠ t in 𝓝 s, ∀ i, t ∈ S i → s ∈ S i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : s ∈ S i
      · exact Eventually.of_forall fun _ _ => hi
      · have he : ∀ᶠ t in 𝓝 s, t ∈ (S i)ᶜ := (hS i).isOpen_compl.mem_nhds hi
        exact he.mono fun _ ht hti => (ht hti).elim
    have hright : ∀ᶠ t in 𝓝[>] s, ∀ i, t ∈ S i → s ∈ S i := nhdsWithin_le_nhds hnear
    obtain ⟨t, ht, hst, ht1⟩ := Filter.nonempty_of_mem (inter_mem hright (Ioc_mem_nhdsGT hs1))
    obtain ⟨i, hti⟩ := mem_iUnion.mp (hcover ⟨hs0.trans hst.le, ht1⟩)
    have hs' : dist (f s) (f 0) ≤ C * s := hs
    refine ⟨t, ?_, hst, ht1⟩
    change dist (f t) (f 0) ≤ C * t
    calc
      _ ≤ dist (f t) (f s) + dist (f s) (f 0) := dist_triangle _ _ _
      _ ≤ C * (t - s) + C * s := by
        rw [← abs_of_nonneg (sub_nonneg.mpr hst.le)]
        exact add_le_add (hle i t hti s (ht i hti)) hs'
      _ = C * t := by ring
  have h : dist (f 1) (f 0) ≤ C * 1 := h1
  simpa only [mul_one] using h

/-- A continuous path with a common speed bound on each member of a finite
closed cover satisfies the same bound between its endpoints. -/
theorem endpoints_of_closed_cover {ι Y : Type*} [Finite ι] [PseudoMetricSpace Y]
    (f : unitInterval → Y) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (S : ι → Set unitInterval) (hS : ∀ i, IsClosed (S i)) (hcover : ∀ s, ∃ i, s ∈ S i)
    (hle : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, dist (f s) (f t) ≤ C * |(s : ℝ) - t|) :
    dist (f 0) (f 1) ≤ C := by
  let π := projIcc (0 : ℝ) 1 zero_le_one
  have hπ : Continuous π := continuous_projIcc
  have h := endpoints_of_closed_cover_real (f ∘ π) (hf.comp hπ) C
    (fun i => π ⁻¹' S i) (fun i => (hS i).preimage hπ)
    (fun s _ => by
      obtain ⟨i, hi⟩ := hcover (π s)
      exact mem_iUnion.mpr ⟨i, hi⟩)
    (fun i s hs t ht => (hle i (π s) hs (π t) ht).trans
      (mul_le_mul_of_nonneg_left (abs_projIcc_sub_projIcc zero_le_one) hC))
  have hπ0 : π 0 = 0 := projIcc_left zero_le_one
  have hπ1 : π 1 = 1 := projIcc_right zero_le_one
  simpa only [Function.comp_apply, hπ0, hπ1, dist_comm (f 1)] using h

end Bolza.ThetaFamily.Dumbbell.DistortionSubdivision

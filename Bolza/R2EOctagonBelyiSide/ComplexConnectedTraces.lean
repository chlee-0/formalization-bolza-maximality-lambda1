/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CompactGraphExtension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Small complex chart disks stay connected after removing their centers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.ComplexConnectedTraces

open Set Metric Filter Topology
open Bolza.R2EOctagonBelyiSide.CompactGraphExtension

theorem isConnected_punctured_disk (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball c r \ {c}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall c r
  have hsource (z : ℂ) : z ∈ e.source := by simp [e]
  have htarget : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hzero : e 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have him : e '' ({0}ᶜ : Set ℂ) = ball c r \ {c} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨htarget ▸ e.map_source (hsource w), ?_⟩
      intro he
      change e w = c at he
      exact hw (e.injOn (hsource w) (hsource 0) (he.trans hzero.symm))
    · rintro ⟨hz, hne⟩
      have hz' : z ∈ e.target := htarget.symm ▸ hz
      refine ⟨e.symm z, ?_, e.right_inv hz'⟩
      intro he
      change e.symm z = 0 at he
      exact hne ((e.right_inv hz').symm.trans ((congrArg e he).trans hzero))
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  rw [← him]
  exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).image e
    (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

theorem connectedTraces_compl_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [ChartedSpace ℂ X] {D : Set X} (hD : D.Finite) : ConnectedTraces Dᶜ := by
  classical
  intro x W hW
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have htarget : e x ∈ e.target := e.map_source hx
  have hxA : W ∩ (D \ {x})ᶜ ∈ 𝓝 x :=
    inter_mem hW ((hD.sdiff.isClosed.isOpen_compl).mem_nhds (fun h => h.2 rfl))
  have hc : ContinuousAt e.symm (e x) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds htarget)
  have hpre : e.target ∩ e.symm ⁻¹' (W ∩ (D \ {x})ᶜ) ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds htarget) (hc.preimage_mem_nhds (by
      rw [e.left_inv hx]
      exact hxA))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hbt : ball (e x) r ⊆ e.target := fun _ hz => (hball hz).1
  let V := e.symm '' ball (e x) r
  have hoV : IsOpen V := e.symm.isOpen_image_of_subset_source isOpen_ball hbt
  have hxV : x ∈ V := ⟨e x, mem_ball_self hr, e.left_inv hx⟩
  have hVW : V ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2.1
  refine ⟨V, hoV.mem_nhds hxV, hVW, ?_⟩
  let A := if x ∈ D then ball (e x) r \ {e x} else ball (e x) r
  have hA : IsConnected A := by
    by_cases h : x ∈ D
    · simpa only [A, if_pos h] using isConnected_punctured_disk (e x) hr
    · simpa only [A, if_neg h] using (convex_ball (e x) r).isConnected ⟨e x, mem_ball_self hr⟩
  have hsub : A ⊆ ball (e x) r := by
    by_cases h : x ∈ D
    · simpa only [A, if_pos h] using
        (sdiff_subset : ball (e x) r \ {e x} ⊆ ball (e x) r)
    · simpa only [A, if_neg h] using (Subset.rfl : ball (e x) r ⊆ ball (e x) r)
  have him : e.symm '' A = V ∩ Dᶜ := by
    have hziff (z : ℂ) (hz : z ∈ ball (e x) r) : e.symm z = x ↔ z = e x := by
      constructor
      · intro he
        exact (e.right_inv (hbt hz)).symm.trans (congrArg e he)
      · rintro rfl
        exact e.left_inv hx
    have hmem (z : ℂ) (hz : z ∈ ball (e x) r) : e.symm z ∈ D ↔ z = e x ∧ x ∈ D := by
      constructor
      · intro hzD
        have he : e.symm z = x := by
          by_contra hn
          exact (hball hz).2.2 ⟨hzD, hn⟩
        exact ⟨(hziff z hz).mp he, he ▸ hzD⟩
      · rintro ⟨he, hxD⟩
        exact ((hziff z hz).mpr he).symm ▸ hxD
    have hAiff (z : ℂ) (hz : z ∈ ball (e x) r) : z ∈ A ↔ e.symm z ∉ D := by
      rw [hmem z hz]
      by_cases h : x ∈ D <;> simp [A, h, hz]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz, rfl⟩, (hAiff z (hsub hz)).mp hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, hD'⟩
      exact ⟨z, (hAiff z hz).mpr hD', rfl⟩
  rw [← him]
  exact hA.image e.symm (e.symm.continuousOn.mono (hsub.trans hbt))

end Bolza.R2EOctagonBelyiSide.ComplexConnectedTraces

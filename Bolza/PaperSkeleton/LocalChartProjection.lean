/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.LocalNeighborhood
import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.LocalChartProjection

open Model Reference HarmonicModel Local Set
open scoped Topology

/-- The image of each positive harmonic ball is a neighborhood if the
marked chart and moduli projection agree on the source of the local chart. -/
theorem chart_image_mem_nhds_of_open_projection {T : Type*} [TopologicalSpace T]
    [TopologicalSpace ModuliPoint] (B : BolzaWitness) (chart : HarmonicChart B)
    (XB : GenusTwo) {r : ℝ} (hr : 0 < r) :
    letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
    ∀ (e : OpenPartialHomeomorph (WPNativeBeltramiComplex.fields B.geometry.rho) T)
      (q : T → ModuliPoint), IsOpenMap q → 0 ∈ e.source →
      q (e 0) = moduliPoint XB →
      (∀ F ∈ e.source, q (e F) = moduliPoint (chart.member F)) →
      (moduliPoint ∘ chart.member) '' {F | wpNorm B F < r} ∈ 𝓝 (moduliPoint XB) := by
  letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
  intro e q hq hzero hcenter hagree
  let ball : Set (WPNativeBeltramiComplex.fields B.geometry.rho) := {F | wpNorm B F < r}
  have hopen : IsOpen ball := by
    change IsOpen {F : WPNativeBeltramiComplex.fields B.geometry.rho | ‖F‖ < r}
    exact isOpen_lt continuous_norm continuous_const
  have hballzero : 0 ∈ ball := by
    change ‖(0 : WPNativeBeltramiComplex.fields B.geometry.rho)‖ < r
    exact lt_of_eq_of_lt norm_zero hr
  have hU : IsOpen (q '' (e '' (e.source ∩ ball))) :=
    hq _ (e.isOpen_image_of_subset_source (e.open_source.inter hopen) inter_subset_left)
  have hmem : moduliPoint XB ∈ q '' (e '' (e.source ∩ ball)) := by
    exact ⟨e 0, ⟨0, ⟨hzero, hballzero⟩, rfl⟩, hcenter⟩
  refine Filter.mem_of_superset (hU.mem_nhds hmem) ?_
  rintro _ ⟨_, ⟨F, ⟨hF, hb⟩, rfl⟩, rfl⟩
  exact ⟨F, hb, (hagree F hF).symm⟩

/-- A marked chart and an open projection to moduli give the qualitative
chart neighborhood at each positive radius in the comparison ball. -/
theorem chart_neighborhood_of_open_projection {T : Type*} [TopologicalSpace T]
    [TopologicalSpace ModuliPoint] (B : BolzaWitness) (chart : HarmonicChart B)
    (XB : GenusTwo) {r : ℝ} (hr : 0 < r) (hle : r ≤ radius) :
    letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
    ∀ (e : OpenPartialHomeomorph (WPNativeBeltramiComplex.fields B.geometry.rho) T)
      (q : T → ModuliPoint), IsOpenMap q → 0 ∈ e.source →
      q (e 0) = moduliPoint XB →
      (∀ F ∈ e.source, q (e F) = moduliPoint (chart.member F)) →
      ChartNeighborhood B chart XB := by
  letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
  intro e q hq hzero hcenter hagree
  exact chart_neighborhood_of_image_mem_nhds B chart XB hle
    ((hagree 0 hzero).symm.trans hcenter)
    (chart_image_mem_nhds_of_open_projection B chart XB hr e q hq hzero hcenter hagree)

end Bolza.PaperSkeleton.LocalChartProjection

#print axioms Bolza.PaperSkeleton.LocalChartProjection.chart_image_mem_nhds_of_open_projection
#print axioms Bolza.PaperSkeleton.LocalChartProjection.chart_neighborhood_of_open_projection

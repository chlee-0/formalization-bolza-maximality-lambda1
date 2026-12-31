/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SphereReciprocal
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The finite and reciprocal complex charts on the actual one-point sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SphereComplex

open Set Topology
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.SphereReciprocal

def finiteChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

def infinityChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  reciprocal.toOpenPartialHomeomorph.trans finiteChart

theorem finiteChart_source : finiteChart.source = ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := by
  rw [finiteChart, OpenPartialHomeomorph.symm_source,
    OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_target,
    ← OnePoint.compl_range_coe, compl_compl]

theorem infinityChart_source :
    infinityChart.source = ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := by
  rw [infinityChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Set.univ_inter, finiteChart_source]
  ext q
  change reciprocal q ≠ OnePoint.infty ↔ q ≠ ((0 : ℂ) : OnePoint ℂ)
  rw [← reciprocal_zero]
  exact not_congr reciprocal.injective.eq_iff

@[simp] theorem finiteChart_symm_apply (z : ℂ) : finiteChart.symm z = (z : OnePoint ℂ) :=
  congrFun (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_apply _) z

@[simp] theorem finiteChart_coe (z : ℂ) : finiteChart (z : OnePoint ℂ) = z :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _

@[simp] theorem infinityChart_symm_apply (z : ℂ) :
    infinityChart.symm z = reciprocal (z : OnePoint ℂ) := by
  change reciprocal.symm (finiteChart.symm z) = _
  rw [finiteChart_symm_apply, reciprocal_symm]

theorem infinityChart_apply (q : OnePoint ℂ) : infinityChart q = finiteChart (reciprocal q) := rfl

@[simp] theorem infinityChart_infty : infinityChart OnePoint.infty = 0 := by
  rw [infinityChart_apply, reciprocal_infty, finiteChart_coe]

theorem infinityChart_coe {z : ℂ} (hz : z ≠ 0) : infinityChart (z : OnePoint ℂ) = 1 / z := by
  rw [infinityChart_apply, reciprocal_coe hz, finiteChart_coe]

open scoped Classical in
instance sphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {finiteChart, infinityChart}
  chartAt q := if q = OnePoint.infty then infinityChart else finiteChart
  mem_chart_source q := by
    by_cases h : q = OnePoint.infty
    · rw [if_pos h, h, infinityChart_source]
      exact OnePoint.infty_ne_coe _
    · rw [if_neg h, finiteChart_source]
      exact h
  chart_mem_atlas q := by
    by_cases h : q = OnePoint.infty <;> simp [h]

private theorem same_chart_analytic (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    ContDiffOn ℂ ω (e.symm.trans e) (e.symm.trans e).source := by
  refine contDiffOn_id.congr fun z hz => ?_
  rw [OpenPartialHomeomorph.trans_source] at hz
  exact e.right_inv hz.1

private theorem finite_infinity_analytic :
    ContDiffOn ℂ ω (finiteChart.symm.trans infinityChart)
      (finiteChart.symm.trans infinityChart).source := by
  have hne (z : ℂ) (hz : z ∈ (finiteChart.symm.trans infinityChart).source) : z ≠ 0 := by
    rw [OpenPartialHomeomorph.trans_source] at hz
    have hh : finiteChart.symm z ∈ infinityChart.source := hz.2
    rw [finiteChart_symm_apply, infinityChart_source] at hh
    simpa only [mem_compl_iff, mem_singleton_iff, OnePoint.coe_eq_coe] using hh
  have ha : ContDiffOn ℂ ω (fun z : ℂ => 1 / z) (finiteChart.symm.trans infinityChart).source :=
    contDiffOn_const.div contDiffOn_id hne
  refine ha.congr fun z hz => ?_
  rw [OpenPartialHomeomorph.trans_apply, finiteChart_symm_apply, infinityChart_coe (hne z hz)]

private theorem infinity_finite_analytic :
    ContDiffOn ℂ ω (infinityChart.symm.trans finiteChart)
      (infinityChart.symm.trans finiteChart).source := by
  have hne (z : ℂ) (hz : z ∈ (infinityChart.symm.trans finiteChart).source) : z ≠ 0 := by
    intro h
    rw [OpenPartialHomeomorph.trans_source] at hz
    have hh : infinityChart.symm z ∈ finiteChart.source := hz.2
    rw [h, infinityChart_symm_apply, reciprocal_zero, finiteChart_source] at hh
    exact hh rfl
  have ha : ContDiffOn ℂ ω (fun z : ℂ => 1 / z) (infinityChart.symm.trans finiteChart).source :=
    contDiffOn_const.div contDiffOn_id hne
  refine ha.congr fun z hz => ?_
  rw [OpenPartialHomeomorph.trans_apply, infinityChart_symm_apply, reciprocal_coe (hne z hz),
    finiteChart_coe]

theorem sphere_transition_analytic (e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ)) :
    ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
  change e ∈ ({finiteChart, infinityChart} : Set _) at he
  change e' ∈ ({finiteChart, infinityChart} : Set _) at he'
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact same_chart_analytic _
  · exact finite_infinity_analytic
  · exact infinity_finite_analytic
  · exact same_chart_analytic _

instance sphereComplexManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    using sphere_transition_analytic e e' he he'

end Bolza.R2EOctagonBelyiSide.SphereComplex

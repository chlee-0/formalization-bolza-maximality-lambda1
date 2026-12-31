/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.SectorInterior

/-! Transfer between the upper-half-plane pullback and its finite target coordinate. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.EdgeChart

open Filter Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (pTriangle pTriangle_isOpenQuotientMap)
open Bolza.R2EOctagonBelyiSide.NormalizedChart (finiteChart_atlas finiteChart_mem)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.SphereComplex (finiteChart)
open Bolza.R2TriangleMap.HalfSector (positiveHalf ClosedDisk)
open Bolza.R2TriangleMap.SectorInterior (triangleCoordinate triangleCoordinate_positive)

local notation "IC" => 𝓘(ℂ)

def pullback (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) : ℍ → OnePoint ℂ :=
  triangleCoordinate e he ∘ pTriangle

def finitePullback (e : positiveHalf ≃ₜ ClosedDisk)
    (he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) : ℂ → ℂ :=
  (finiteChart ∘ pullback e he) ∘ UpperHalfPlane.ofComplex

variable {e : positiveHalf ≃ₜ ClosedDisk}
  {he : ∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
    (z : ℍ).re = 0 ∨ boundary (z : ℍ)}

private theorem pullback_continuous : Continuous (pullback e he) :=
  (triangleCoordinate e he).continuous.comp pTriangle_isOpenQuotientMap.continuous

private theorem pullback_mem_source (z : positiveHalf) :
    pullback e he z ∈ finiteChart.source := by
  change triangleCoordinate e he (pTriangle z) ∈ finiteChart.source
  rw [triangleCoordinate_positive]
  exact finiteChart_mem _

theorem finitePullback_germ (z : positiveHalf) {seam : ℂ → Prop}
    (hoff : ∀ᶠ w : ℍ in 𝓝 (z : ℍ), ¬ seam (w : ℂ) → MDifferentiableAt IC IC (pullback e he) w) :
    ∀ᶠ v in 𝓝 ((z : ℍ) : ℂ), ContinuousAt (finitePullback e he) v ∧
      (¬ seam v → DifferentiableAt ℂ (finitePullback e he) v) := by
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq (z : ℍ), eventually_map]
  have hnear : ∀ᶠ w in 𝓝 (z : ℍ), pullback e he w ∈ finiteChart.source :=
    (pullback_continuous (e := e) (he := he)).continuousAt.preimage_mem_nhds
      (finiteChart.open_source.mem_nhds (pullback_mem_source (e := e) (he := he) z))
  filter_upwards [hnear, hoff] with w hw hd
  have hchart : ContMDiffAt IC IC ω finiteChart (pullback e he w) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas finiteChart_atlas) hw
  have hF : ContinuousAt (finiteChart ∘ pullback e he) w :=
    hchart.continuousAt.comp (pullback_continuous (e := e) (he := he)).continuousAt
  have hc : ContinuousAt UpperHalfPlane.ofComplex (w : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_ofComplex w.im_pos).continuousAt
  refine ⟨?_, fun hne => ?_⟩
  · exact (show ContinuousAt (finiteChart ∘ pullback e he) (UpperHalfPlane.ofComplex (w : ℂ)) by
      simpa only [UpperHalfPlane.ofComplex_apply] using hF).comp hc
  · have hm : MDifferentiableAt IC IC (finiteChart ∘ pullback e he) w :=
      (hchart.mdifferentiableAt (by simp)).comp w (hd hne)
    exact UpperHalfPlane.mdifferentiableAt_iff.mp hm

theorem pullback_of_finitePullback (z : positiveHalf)
    (hd : DifferentiableAt ℂ (finitePullback e he) ((z : ℍ) : ℂ)) :
    MDifferentiableAt IC IC (pullback e he) z := by
  have hmd : MDifferentiableAt IC IC (finiteChart ∘ pullback e he) (z : ℍ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mpr hd
  have hz := pullback_mem_source (e := e) (he := he) z
  have hinv : ContMDiffAt IC IC ω finiteChart.symm (finiteChart (pullback e he z)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas finiteChart_atlas)
      (finiteChart.map_source hz)
  apply ((hinv.mdifferentiableAt (by simp)).comp (z : ℍ) hmd).congr_of_eventuallyEq
  filter_upwards [(pullback_continuous (e := e) (he := he)).continuousAt.preimage_mem_nhds
    (finiteChart.open_source.mem_nhds hz)] with w hw
  exact (finiteChart.left_inv hw).symm

end Bolza.R2TriangleMap.EdgeChart

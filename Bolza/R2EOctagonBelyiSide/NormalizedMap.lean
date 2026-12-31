/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MarkedValues
public import Bolza.R2EOctagonBelyiSide.R2FInterface
public import Bolza.R2EOctagonBelyiSide.SphereMarking
public import Bolza.R2EOctagonBelyiSide.TriangleComplex

/-! The normalized map once the unmarked compact genus-zero equivalence is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.NormalizedMap

open Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.MarkedValues
open Bolza.R2EOctagonBelyiSide.SphereMarking (exists_mark_three)
open Bolza.R2EOctagonBelyiSide.TriangleComplex (triangleMap_analytic)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)

local notation "IC" => 𝓘(ℂ)

/-- The unmarked conformal equivalence is the remaining genus-zero input. -/
abbrev ConformalSphere := Diffeomorph IC IC TriangleQuotient (OnePoint ℂ) ω

structure Normalization where
  map : ConformalSphere
  center_zero : map (pTriangle Points.center) = ((0 : ℂ) : OnePoint ℂ)
  midpoint_one : map (pTriangle Points.midpoint) = ((1 : ℂ) : OnePoint ℂ)
  vertex_infty : map (pTriangle vertex) = OnePoint.infty

theorem normalization_of_conformalSphere (F : ConformalSphere) : Nonempty Normalization := by
  obtain ⟨S, hc, hm, hv⟩ := exists_mark_three
    (F (pTriangle Points.center)) (F (pTriangle Points.midpoint)) (F (pTriangle vertex))
    (F.injective.ne center_ne_midpoint) (F.injective.ne center_ne_vertex)
    (F.injective.ne midpoint_ne_vertex)
  exact ⟨⟨F.trans S, hc, hm, hv⟩⟩

def betaOct (N : Normalization) : XOct → OnePoint ℂ :=
  N.map ∘ triangleMap

theorem betaOct_analytic (N : Normalization) : ContMDiff IC IC ω (betaOct N) :=
  N.map.contMDiff_toFun.comp triangleMap_analytic

theorem betaOct_fiber (N : Normalization) (x : TriangleQuotient) :
    betaOct N ⁻¹' {N.map x} = triangleMap ⁻¹' {x} := by
  ext y
  change N.map (triangleMap y) = N.map x ↔ triangleMap y = x
  exact N.map.injective.eq_iff

theorem betaOct_zero_fiber (N : Normalization) :
    betaOct N ⁻¹' {((0 : ℂ) : OnePoint ℂ)} = {pOct Points.center} := by
  rw [← N.center_zero, betaOct_fiber, MarkedFibers.fiber_center]

theorem betaOct_one_fiber (N : Normalization) :
    betaOct N ⁻¹' {((1 : ℂ) : OnePoint ℂ)} =
      range (fun j : Fin 4 => pOct ((↑(r ^ j.val) : ℍ ≃ᵢ ℍ) Points.midpoint)) := by
  rw [← N.midpoint_one, betaOct_fiber, MidpointFiber.fiber_midpoint]

theorem betaOct_one_fiber_card (N : Normalization) :
    Nat.card (betaOct N ⁻¹' {((1 : ℂ) : OnePoint ℂ)} : Set XOct) = 4 := by
  rw [← N.midpoint_one, betaOct_fiber, MidpointFiber.fiber_midpoint_card]

theorem betaOct_infty_fiber (N : Normalization) :
    betaOct N ⁻¹' {OnePoint.infty} = {pOct vertex} := by
  rw [← N.vertex_infty, betaOct_fiber, MarkedFibers.fiber_vertex]

def branchValues : Set (OnePoint ℂ) :=
  {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}

private theorem normalization_preimage (N : Normalization) :
    N.map ⁻¹' branchValues = {pTriangle Points.center, pTriangle Points.midpoint, pTriangle vertex} := by
  ext x
  simp only [branchValues, mem_preimage, mem_insert_iff, mem_singleton_iff, ← N.center_zero,
    ← N.midpoint_one, ← N.vertex_infty]
  exact or_congr N.map.injective.eq_iff
    (or_congr N.map.injective.eq_iff N.map.injective.eq_iff)

theorem normalized_regular (N : Normalization) :
    N.map.toHomeomorph.symm ⁻¹' ({pTriangle Points.center, pTriangle Points.midpoint,
      pTriangle vertex}ᶜ : Set TriangleQuotient) = branchValuesᶜ := by
  rw [← normalization_preimage N, ← preimage_compl]
  ext y
  change N.map (N.map.toHomeomorph.symm y) ∈ branchValuesᶜ ↔ y ∈ branchValuesᶜ
  have he : N.map (N.map.toHomeomorph.symm y) = y :=
    N.map.toHomeomorph.apply_symm_apply y
  rw [he]

theorem betaOct_covering (N : Normalization) : IsCoveringMapOn (betaOct N) branchValuesᶜ := by
  have h := isCoveringMapOn_marked_compl.homeomorph_comp N.map.toHomeomorph
  rw [normalized_regular N] at h
  exact h

theorem betaOct_regular_fiber_eight (N : Normalization) (y : OnePoint ℂ)
    (hy : y ∈ branchValuesᶜ) : Nonempty ((betaOct N ⁻¹' {y} : Set XOct) ≃ Fin 8) := by
  let x := N.map.toHomeomorph.symm y
  have hx : x ∈ ({pTriangle Points.center, pTriangle Points.midpoint, pTriangle vertex}ᶜ :
        Set TriangleQuotient) := by
    rw [← normalized_regular N] at hy
    exact hy
  have he : N.map x = y := N.map.toHomeomorph.apply_symm_apply y
  rw [← he, betaOct_fiber]
  exact marked_compl_fiber_eight x hx

/-- The normalized source presentation for the R2f comparison. -/
def octagonQuotient (N : Normalization) : R2FMetricTransport.Base.OctagonQuotient XOct :=
  R2FInterface.octagonQuotient (betaOct N)

end Bolza.R2EOctagonBelyiSide.NormalizedMap

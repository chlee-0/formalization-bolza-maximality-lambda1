/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.ConeExhaustion
public import Bolza.R2EOctagonBelyiSide.MarkedFibers
import Mathlib.Tactic.NormNum

/-! The degree-eight ordinary cover over the complement of the distinct marked values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.MarkedValues

open Set Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.ConeExhaustion
open Bolza.R2EOctagonBelyiSide.MarkedFibers (fiber_center fiber_vertex)
open Bolza.R2EOctagonBelyiSide.MidpointFiber (fiber_midpoint_card)
open Bolza.R2EOctagonBelyiSide.RegularCover
open Bolza.R2EOctagonBelyiSide.SectorVertices (center_vertex_dist_lt_systole vertex_ne_center)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

private theorem singleton_fiber_card {y : TriangleQuotient} {x : XOct}
    (he : triangleMap ⁻¹' {y} = {x}) :
    Nat.card (triangleMap ⁻¹' {y} : Set XOct) = 1 := by
  classical
  rw [he, Nat.card_eq_fintype_card, Set.card_singleton]

theorem center_ne_vertex : pTriangle Points.center ≠ pTriangle vertex := by
  intro he
  have hy : pOct vertex ∈ triangleMap ⁻¹' {pTriangle Points.center} := by
    change triangleMap (pOct vertex) = pTriangle Points.center
    exact (triangleMap_pOct vertex).trans he.symm
  rw [fiber_center] at hy
  have hp : pOct Points.center = pOct vertex := (mem_singleton_iff.mp hy).symm
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff octagonGroup Points.center vertex).mp hp
  have hg1 : g ≠ 1 := by
    intro h
    apply vertex_ne_center
    simpa only [h, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hg.symm
  have hdist := BolzaQuaternionOrder.bolza_displacement g hg1 Points.center
  rw [hg] at hdist
  exact (not_le_of_gt center_vertex_dist_lt_systole) hdist

theorem center_ne_midpoint : pTriangle Points.center ≠ pTriangle Points.midpoint := by
  intro he
  have hc := singleton_fiber_card fiber_center
  rw [he, fiber_midpoint_card] at hc
  norm_num at hc

theorem midpoint_ne_vertex : pTriangle Points.midpoint ≠ pTriangle vertex := by
  intro he
  have hc := singleton_fiber_card fiber_vertex
  rw [← he, fiber_midpoint_card] at hc
  norm_num at hc

theorem regularValues_eq_marked_compl :
    regularValues = ({pTriangle Points.center, pTriangle Points.midpoint, pTriangle vertex}ᶜ :
      Set TriangleQuotient) := by
  rw [← exceptionalValues_eq_marked, compl_compl]

theorem isCoveringMapOn_marked_compl :
    IsCoveringMapOn triangleMap
      ({pTriangle Points.center, pTriangle Points.midpoint, pTriangle vertex}ᶜ :
        Set TriangleQuotient) := by
  rw [← regularValues_eq_marked_compl]
  exact isCoveringMapOn_regularValues

theorem marked_compl_fiber_eight (y : TriangleQuotient)
    (hy : y ∈ ({pTriangle Points.center, pTriangle Points.midpoint, pTriangle vertex}ᶜ :
      Set TriangleQuotient)) : Nonempty ((triangleMap ⁻¹' {y} : Set XOct) ≃ Fin 8) := by
  rw [← regularValues_eq_marked_compl] at hy
  exact regularFiber_eight y hy

end Bolza.R2EOctagonBelyiSide.MarkedValues

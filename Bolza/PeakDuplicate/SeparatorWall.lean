/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakDuplicate.InitialPerpendicular
import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakDuplicate.SeparatorWall

open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open Bolza.PaperSkeleton.Straightening.Carriers Bolza.PaperSkeleton.Straightening.SimpleGeodesics
open Bolza.PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open Bolza.HyperbolicPolygons.Coordinates Bolza.HyperbolicPolygons.Lines
open Bolza.HyperbolicPolygons.Perpendicular (perpendicular_intersection_unique)
open Bolza.PaperSkeleton.MetricPants.LorentzLineMotion (perpendiculars_eq_of_intersection)
open Bolza.PeakDuplicate.InitialPerpendicular (perpendicular_through_point)
open scoped UpperHalfPlane

/-- Identify the cuff preimage by the public carrier and deck-fiber lemmas. -/
theorem projection_mem_iff_translate {X : Surface} (ξ : SimpleGeodesic X) {g : X.group}
    (a : AxisData X g) (hrep : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    (z : ℍ) : X.projection z ∈ range ξ.path ↔ ∃ i : X.group, z ∈ carrier (i * g * i⁻¹) := by
  rw [path_range_eq_periodic_range ξ, simpleGeodesic_range_eq_projected_carrier ξ a hrep hlen]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨i, hi⟩ := (projection_eq_iff_deck X w z).mp he
    refine ⟨i, ?_⟩
    rw [carrier_conj]
    exact ⟨w, hw, hi⟩
  · rintro ⟨i, hi⟩
    rw [carrier_conj] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    exact ⟨w, hw, (projection_invariant X i w).symm⟩

/-- A complete separator lift contained in a cuff wall is that wall.
Two distinct points of the smaller line determine the same perpendicular
at the first point. -/
theorem carrier_eq_of_subset (J L : GeodesicLine) (h : J.carrier ⊆ L.carrier) :
    J.carrier = L.carrier := by
  obtain ⟨A, hA, _, hJ, _⟩ := geodesicLine_parametrization J
  let p := A 0
  let q := A 1
  have hp : p ∈ J.carrier := hJ ▸ mem_range_self 0
  have hq : q ∈ J.carrier := hJ ▸ mem_range_self 1
  have hne : q ≠ p := fun he => one_ne_zero (hA.injective he)
  obtain ⟨R, _, hpR, _, _, hRJ⟩ := perpendicular_through_point J p
  have hJR : J.Perpendicular R := (form_comm _ _).trans hRJ
  have hk : form R.outward (coord q) ≠ 0 := by
    intro hz
    exact hne (perpendicular_intersection_unique J R hJR hp hpR hq ((form_comm _ _).trans hz))
  have hex := endpoint_expansion J R hp hpR hq hJR
  have he := congrArg (fun v => form v L.outward) hex
  change form (coord q) L.outward = _ at he
  have hpL : form (coord p) L.outward = 0 := h hp
  have hqL : form (coord q) L.outward = 0 := h hq
  rw [hqL, form_add_left, form_smul_left, form_smul_left, hpL, mul_zero, zero_add] at he
  have hLR : L.Perpendicular R := (form_comm _ _).trans ((mul_eq_zero.mp he.symm).resolve_left hk)
  exact perpendiculars_eq_of_intersection R J L hJR hLR hpR hp hp (h hp)

end Bolza.PeakDuplicate.SeparatorWall

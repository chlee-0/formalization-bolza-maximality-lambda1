/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
public import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
import Bolza.PaperSkeleton.MetricPants.AxisSeparation
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistLocalCuffLine

open Set Metric Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Carriers Straightening.Simplicity Straightening.SimpleGeodesics
open MetricPants.AxisSeparation MetricPants.LorentzCuffLine MetricPants.LorentzLineMotion
open HyperbolicPolygons.Lines FiniteTraces.Realization
open scoped UpperHalfPlane

variable {X : Surface}

private theorem line_of_axis {g : X.group} (a : AxisData X g) :
    ∃ L : GeodesicLine, L.carrier = carrier g := by
  let e := ThinPartUniformizingAction.nativeSL2 a.matrix
  obtain ⟨L, hL⟩ := lorentz_image_vertical e
  refine ⟨L, hL.trans ?_⟩
  rw [← axisCarrier_eq_carrier a]
  ext z
  rw [mem_axisCarrier_iff a]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (e.symm (e w)).re = 0
    rwa [e.symm_apply_apply]
  · intro hz
    exact ⟨e.symm z, hz, e.apply_symm_apply z⟩

/-- In a small native ball about a lift of any simple geodesic, its
entire preimage is the one geodesic line through the chosen lift. -/
theorem exists_local_cuff_line (c : SimpleGeodesic X) (z : ℍ)
    (hz : X.projection z ∈ range c.path) :
    ∃ (L : GeodesicLine) (r : ℝ), 0 < r ∧ z ∈ L.carrier ∧
      ∀ u ∈ ball z r, X.projection u ∈ range c.path ↔ u ∈ L.carrier := by
  obtain ⟨g, hprim, hcross, hrep, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hprim.1
  have hc : range c.path = X.projection '' carrier g :=
    (path_range_eq_periodic_range c).trans (simpleGeodesic_range_eq_projected_carrier c a hrep hlen)
  obtain ⟨x, hx, hxproj⟩ := hc.le hz
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X x z).mp hxproj
  let K : ℍ ≃ᵢ ℍ := k
  obtain ⟨L₀, hL₀⟩ := line_of_axis a
  let L := transportLine K L₀
  have hL : L.carrier = K '' carrier g :=
    (transportLine_carrier K L₀).trans (congrArg (fun S : Set ℍ => K '' S) hL₀)
  obtain ⟨r, hr, hsep⟩ := separated_translates (h := g) a
  refine ⟨L, r, hr, hL.symm.le ⟨x, hx, hk⟩, ?_⟩
  intro u hu
  constructor
  · intro h
    obtain ⟨v, hv, hvproj⟩ := hc.le h
    obtain ⟨j, hj⟩ := (projection_eq_iff_deck X v u).mp hvproj
    let d := k⁻¹ * j
    have hd : (d : ℍ ≃ᵢ ℍ) v = K.symm u := congrArg K.symm hj
    have hmem : K.symm u ∈ carrier (d * g * d⁻¹) :=
      (carrier_conj d g).symm.le ⟨v, hv, hd⟩
    have he : carrier g = carrier (d * g * d⁻¹) := by
      by_contra hne
      have hdg : d * g * d⁻¹ ≠ 1 := by
        intro he
        apply hprim.1
        calc
          g = d⁻¹ * (d * g * d⁻¹) * d := by group
          _ = 1 := by rw [he]; simp
      have hdis : Disjoint (carrier g) (carrier (d * g * d⁻¹)) :=
        Set.disjoint_left.mpr fun w hw₁ hw₂ => hcross d ⟨hprim.1, hdg, hne, w, hw₁, hw₂⟩
      have hdist := hsep d hdis x hx (K.symm u) hmem
      rw [← K.isometry.dist_eq x (K.symm u), K.apply_symm_apply] at hdist
      change r ≤ dist (K x) u at hdist
      rw [show K x = z from hk, dist_comm z u] at hdist
      exact (not_le_of_gt (mem_ball.mp hu)) hdist
    exact hL.symm.le ⟨K.symm u, he.symm.le hmem, K.apply_symm_apply u⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := hL.le h
    exact hc.symm.le ⟨v, hv, (projection_invariant X k v).symm⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistLocalCuffLine

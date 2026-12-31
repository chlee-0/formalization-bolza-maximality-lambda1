/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.HyperbolicPolygons.Hexagon
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasWallFamily

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics
open PaperSkeleton.BersDraft.FiniteTraces.Realization
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.SimpleGeodesics
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open PaperSkeleton.MetricPants.LorentzCuffLine
open HyperbolicPolygons.Lines
open scoped UpperHalfPlane

/-- The actual complete lines in the preimage of a trace in the cover. -/
structure WallFamily (T : Set ℍ) where
  Index : Type
  line : Index → GeodesicLine
  mem_iff : ∀ z : ℍ, z ∈ T ↔ ∃ i, z ∈ (line i).carrier

/-- A simple cuff has a wall for each distinct lifted carrier. -/
def DisjointWalls {T : Set ℍ} (W : WallFamily T) : Prop :=
  Pairwise fun i j => Disjoint (W.line i).carrier (W.line j).carrier

private theorem lorentz_of_axis {X : Surface} {g : X.group} (a : AxisData X g) :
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

private theorem distinct_axis_lifts_disjoint {X : Surface} {g : X.group}
    (hg : g ≠ 1) (hn : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹)) (i j : X.group)
    (hij : carrier (i * g * i⁻¹) ≠ carrier (j * g * j⁻¹)) :
    Disjoint (carrier (i * g * i⁻¹)) (carrier (j * g * j⁻¹)) := by
  let k := i⁻¹ * j
  have hconj : j * g * j⁻¹ = i * (k * g * k⁻¹) * i⁻¹ := by dsimp [k]; group
  have hne : carrier g ≠ carrier (k * g * k⁻¹) := by
    intro he
    apply hij
    rw [hconj, carrier_conj, carrier_conj, he]
  have hk : k * g * k⁻¹ ≠ 1 := by
    intro he
    apply hg
    calc
      g = k⁻¹ * (k * g * k⁻¹) * k := by group
      _ = 1 := by rw [he]; group
  have hdis : Disjoint (carrier g) (carrier (k * g * k⁻¹)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact hn k ⟨hg, hk, hne, z, hz, hz'⟩
  rw [hconj, carrier_conj, carrier_conj]
  exact (disjoint_image_iff (i : ℍ ≃ᵢ ℍ).injective).mpr hdis

theorem cuff_walls {X : Surface} (c : SimpleGeodesic X) :
    ∃ W : WallFamily (X.projection ⁻¹' range c.path), DisjointWalls W := by
  obtain ⟨g, hg, hnc, hrep, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  let I := range (fun k : X.group => carrier (k * g * k⁻¹))
  have hex (i : I) : ∃ L : GeodesicLine, L.carrier = (i : Set ℍ) := by
    obtain ⟨k, hk⟩ := i.property
    have hk' : k * g * k⁻¹ ≠ 1 := by
      intro he
      apply hg.1
      calc
        g = k⁻¹ * (k * g * k⁻¹) * k := by group
        _ = 1 := by rw [he]; group
    obtain ⟨b⟩ := axisData_nonempty X _ hk'
    obtain ⟨L, hL⟩ := lorentz_of_axis b
    exact ⟨L, hL.trans hk⟩
  have hproj : X.projection '' carrier g = range c.path := by
    rw [path_range_eq_periodic_range c]
    exact (simpleGeodesic_range_eq_projected_carrier c a hrep hlen).symm
  refine ⟨⟨I, fun i => (hex i).choose, ?_⟩, ?_⟩
  · intro z
    constructor
    · intro hz
      change X.projection z ∈ range c.path at hz
      rw [← hproj] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      obtain ⟨k, hk⟩ := (projection_eq_iff_deck X w z).mp hwz
      let i : I := ⟨carrier (k * g * k⁻¹), ⟨k, rfl⟩⟩
      refine ⟨i, ?_⟩
      rw [(hex i).choose_spec]
      change z ∈ carrier (k * g * k⁻¹)
      rw [carrier_conj]
      exact ⟨w, hw, hk⟩
    · rintro ⟨i, hi⟩
      rw [(hex i).choose_spec] at hi
      obtain ⟨k, hk⟩ := i.property
      have hki : carrier (k * g * k⁻¹) = (i : Set ℍ) := hk
      have hi' : z ∈ carrier (k * g * k⁻¹) := hki.symm ▸ hi
      rw [carrier_conj k g] at hi'
      obtain ⟨w, hw, rfl⟩ := hi'
      change X.projection ((k : ℍ ≃ᵢ ℍ) w) ∈ range c.path
      rw [PaperSkeleton.ClosedGeodesicsLoops.projection_invariant, ← hproj]
      exact mem_image_of_mem _ hw
  · intro i j hij
    change Disjoint ((hex i).choose.carrier) ((hex j).choose.carrier)
    rw [(hex i).choose_spec, (hex j).choose_spec]
    obtain ⟨k, hk⟩ := i.property
    obtain ⟨m, hm⟩ := j.property
    have hki : carrier (k * g * k⁻¹) = (i : Set ℍ) := hk
    have hmj : carrier (m * g * m⁻¹) = (j : Set ℍ) := hm
    have hne : carrier (k * g * k⁻¹) ≠ carrier (m * g * m⁻¹) :=
      fun he => hij (Subtype.ext (hki.symm.trans (he.trans hmj)))
    rw [← hki, ← hmj]
    exact distinct_axis_lifts_disjoint hg.1 hnc k m hne

end Bolza.PeakTraceLemmasWallFamily

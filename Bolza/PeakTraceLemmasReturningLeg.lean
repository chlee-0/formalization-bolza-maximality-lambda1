/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTraceLemmasWallContact
public import Bolza.PaperSkeleton.Straightening.Carriers
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideConsecutive
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasReturningLeg

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.CrosscutLift
open PaperSkeleton.BersDraft.HyperellipticQuotientWindingOrder (disjoint_translates_of_simple)
open PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideConsecutive
open PaperSkeleton.BersDraft.HyperellipticQuotientWindingSlideRay
open HyperbolicPolygons.Lines Bolza.PeakTraceLemmasWallFamily
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- Choose the wall family using the representative in the actual
crossing development, so that its lifted exit walls are among the indices. -/
theorem cuff_walls_for_axis (ξ : SimpleGeodesic X.val) {g : X.val.group}
    (hrep : Represents X.val g ξ.path) (hlen : ξ.length = translationLength X.val g) :
    ∃ W : WallFamily (X.val.projection ⁻¹' range ξ.path),
      DisjointWalls W ∧ ∀ k : X.val.group, ∃ i : W.Index,
        (W.line i).carrier = carrier (k * g * k⁻¹) := by
  have hg := nonidentity_of_represents ξ.path ξ.essential hrep
  obtain ⟨A⟩ := axisData_nonempty X.val g hg
  let I := range (fun k : X.val.group => carrier (k * g * k⁻¹))
  have hLines (i : I) : ∃ L : GeodesicLine, L.carrier = (i : Set ℍ) := by
    obtain ⟨k, hk⟩ := i.property
    have hk' : k * g * k⁻¹ ≠ 1 := by
      intro he
      apply hg
      calc
        g = k⁻¹ * (k * g * k⁻¹) * k := by group
        _ = 1 := by rw [he]; group
    obtain ⟨B⟩ := axisData_nonempty X.val _ hk'
    obtain ⟨L, hL⟩ := axis_is_lorentz_line B
    exact ⟨L, hL.trans hk⟩
  let W : WallFamily (X.val.projection ⁻¹' range ξ.path) :=
    ⟨I, fun i => (hLines i).choose, fun z => by
      change X.val.projection z ∈ range ξ.path ↔ ∃ i : I, z ∈ (hLines i).choose.carrier
      rw [cuff_preimage ξ A hrep hlen]
      constructor
      · rintro ⟨k, hk⟩
        let i : I := ⟨carrier (k * g * k⁻¹), ⟨k, rfl⟩⟩
        exact ⟨i, (hLines i).choose_spec.symm ▸ hk⟩
      · rintro ⟨i, hi⟩
        obtain ⟨k, hk⟩ := i.property
        have hcar : carrier (k * g * k⁻¹) = (i : Set ℍ) := hk
        exact ⟨k, hcar.symm ▸ ((hLines i).choose_spec ▸ hi)⟩⟩
  refine ⟨W, ?_, ?_⟩
  · intro i j hij
    obtain ⟨k, hk⟩ := i.property
    obtain ⟨m, hm⟩ := j.property
    have hki : carrier (k * g * k⁻¹) = (i : Set ℍ) := hk
    have hmj : carrier (m * g * m⁻¹) = (j : Set ℍ) := hm
    have hne : carrier (k * g * k⁻¹) ≠ carrier (m * g * m⁻¹) :=
      fun he => hij (Subtype.ext (hki.symm.trans (he.trans hmj)))
    change Disjoint (hLines i).choose.carrier (hLines j).choose.carrier
    rw [(hLines i).choose_spec, (hLines j).choose_spec, ← hki, ← hmj]
    exact disjoint_translates_of_simple ξ hrep k m hne
  · intro k
    let i : I := ⟨carrier (k * g * k⁻¹), ⟨k, rfl⟩⟩
    exact ⟨i, (hLines i).choose_spec⟩

end Bolza.PeakTraceLemmasReturningLeg

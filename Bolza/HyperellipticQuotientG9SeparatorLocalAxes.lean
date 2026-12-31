/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorLocalAxes

open Set Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Carriers Straightening.Simplicity MetricPants.FermiStrips
open BersDraft.HyperellipticQuotientSingleCuff
open scoped UpperHalfPlane

variable {X : Surface}

private theorem cuffStrip_deck_ne_one {c : SimpleGeodesic X} (A : CuffStrip c) :
    A.deck ≠ 1 := by
  intro he
  have h := A.axis.positive
  rw [he] at h
  simpa [translationLength] using h

/-- Use the translated Fermi strip through the chosen point. In this
open patch the full preimage trace agrees with just the centered axis. -/
theorem exists_local_trace_axis (c : SimpleGeodesic X) {z : ℍ}
    (hz : X.projection z ∈ range c.path) :
    ∃ (g : X.group) (V : Set ℍ),
      g ≠ 1 ∧ z ∈ carrier g ∧ X.projection '' carrier g = range c.path ∧
        IsOpen V ∧ z ∈ V ∧
        ∀ w ∈ V, X.projection w ∈ range c.path ↔ w ∈ carrier g := by
  obtain ⟨A⟩ := exists_cuffStrip c
  have hm : X.projection z ∈ X.projection '' carrier A.deck := A.axis_trace.symm ▸ hz
  obtain ⟨v, hv, hvz⟩ := hm
  obtain ⟨j, hj⟩ := (projection_eq_iff_deck X v z).mp hvz
  let e : ℍ ≃ᵢ ℍ := j
  let g : X.group := j * A.deck * j⁻¹
  let V := e '' (chart A.axis '' (Ioo (-A.radius) A.radius ×ˢ (univ : Set ℝ)))
  have hg : g ≠ 1 := by
    intro he
    apply cuffStrip_deck_ne_one A
    calc
      A.deck = j⁻¹ * g * j := by dsimp [g]; group
      _ = 1 := by rw [he, mul_one, inv_mul_cancel]
  have hcarrier : carrier g = e '' carrier A.deck := carrier_conj j A.deck
  have hzg : z ∈ carrier g := by
    rw [hcarrier]
    exact ⟨v, hv, hj⟩
  have hproj : X.projection '' carrier g = range c.path := by
    rw [hcarrier, Set.image_image, ← A.axis_trace]
    exact congrArg (fun f : ℍ → X.carrier => f '' carrier A.deck)
      (funext (projection_invariant X j))
  have hV : IsOpen V :=
    e.toHomeomorph.isOpenMap _ ((chart A.axis).isOpenMap _ (isOpen_Ioo.prod isOpen_univ))
  have hzV : z ∈ V := by
    obtain ⟨p, hp⟩ := (chart A.axis).surjective v
    have hr : p.1 = 0 := (chart_carrier A.axis p).mp (hp.symm ▸ hv)
    refine ⟨v, ⟨p, ⟨?_, mem_univ _⟩, hp⟩, hj⟩
    rw [hr]
    exact ⟨neg_lt_zero.mpr A.positive, A.positive⟩
  refine ⟨g, V, hg, hzg, hproj, hV, hzV, ?_⟩
  rintro _ ⟨_, ⟨⟨r, t⟩, hrt, rfl⟩, rfl⟩
  constructor
  · intro h
    have htrace : X.projection (chart A.axis (r, t)) ∈ range c.path := by
      simpa only [e, projection_invariant] using h
    have hrs : |r| < A.radius := abs_lt.mpr hrt.1
    have hzero : r = 0 := by
      by_contra hne
      exact A.off_axis r t hrs hne htrace
    rw [hcarrier]
    exact mem_image_of_mem e ((chart_carrier A.axis (r, t)).mpr hzero)
  · exact fun h => hproj ▸ mem_image_of_mem X.projection h

end Bolza.HyperellipticQuotientG9SeparatorLocalAxes

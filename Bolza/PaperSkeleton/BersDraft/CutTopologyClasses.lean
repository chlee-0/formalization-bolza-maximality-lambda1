/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.FiniteTraces
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyClasses

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLengths ClosedGeodesicsHomotopy
open FiniteTraces FiniteTraces.Conjugacy FiniteTraces.Orientation
open scoped UpperHalfPlane Topology

private theorem reverse_represents {X : Surface} {x : X.carrier} {g : X.group}
    {p : Path x x} (h : Represents X g p) : Represents X g⁻¹ p.symm := by
  obtain ⟨G, hG, hend⟩ := h
  refine ⟨⟨fun t => G (unitInterval.symm t), G.continuous.comp unitInterval.continuous_symm⟩,
    ?_, ?_⟩
  · funext t
    change X.projection (G (unitInterval.symm t)) = p (unitInterval.symm t)
    exact congrFun hG _
  · change G (unitInterval.symm 1) = (g : ℍ ≃ᵢ ℍ).symm (G (unitInterval.symm 0))
    rw [unitInterval.symm_one, unitInterval.symm_zero, hend, IsometryEquiv.symm_apply_apply]

private theorem trace_eq_of_unorientedFreeHomotopic {X : Surface} (c d : SimpleGeodesic X)
    (h : FreeHomotopic X c.path d.path ∨ FreeHomotopic X c.path d.path.symm) :
    range c.path = range d.path := by
  obtain ⟨g, _, hc, _⟩ := simpleGeodesic_length_eq_translation X c
  rcases h with h | h
  · have hd := represents_of_freeHomotopic X g c.path d.path hc h
    exact (trace_eq_classTrace c hc).trans (trace_eq_classTrace d hd).symm
  · have hd := reverse_represents (represents_of_freeHomotopic X g c.path d.path.symm hc h)
    rw [Path.symm_symm] at hd
    rw [trace_eq_classTrace c hc, trace_eq_classTrace d hd, classTrace_mk X g,
      classTrace_mk X g⁻¹, carrier_inv g]

/-- Disjoint simple geodesics represent distinct unoriented free homotopy classes. -/
theorem not_unorientedFreeHomotopic_of_disjoint {X : Surface}
    (c d : SimpleGeodesic X) (hd : Disjoint (range c.path) (range d.path)) :
    ¬ (FreeHomotopic X c.path d.path ∨ FreeHomotopic X c.path d.path.symm) := by
  intro h
  have he := trace_eq_of_unorientedFreeHomotopic c d h
  have hx : c.path 0 ∈ range c.path := mem_range_self 0
  exact (Set.disjoint_left.mp hd) hx (he ▸ hx)

end Bolza.PaperSkeleton.BersDraft.CutTopologyClasses

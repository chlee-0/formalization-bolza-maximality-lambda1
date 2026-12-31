/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Conjugacy
public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation
public import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization

/-!
Fixed-surface short traces for `Maximum.Marked.finiteShort`.
This supplies the finite reduction used in the Gendulphe §5.2.1 step.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.FiniteTraces

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsFinite ClosedGeodesicsLengths
open Straightening.Carriers Straightening.SimpleGeodesics
open Conjugacy Orientation Realization

variable {X : Surface}

/-- A realized class determines the trace for every choice of based loop
and lift that represents it. -/
theorem trace_eq_classTrace (c : SimpleGeodesic X) {g : X.group}
    (hc : Represents X g c.path) : range c.path = classTrace X (ConjClasses.mk g) := by
  obtain ⟨h, hh, hrep, hlen⟩ := simpleGeodesic_length_eq_translation X c
  obtain ⟨a⟩ := axisData_nonempty X h hh
  have hclass := ConjClasses.mk_eq_mk_iff_isConj.mpr (represents_isConj c.path hrep hc)
  rw [path_range_eq_periodic_range c, simpleGeodesic_range_eq_projected_carrier c a hrep hlen,
    ← classTrace_mk X h, hclass]

/-- The trace depends only on the unoriented class, allowing arbitrary
relative phase of the two parametrizations. -/
theorem trace_eq_of_isConj_or_inv (c d : SimpleGeodesic X) {g h : X.group}
    (hc : Represents X g c.path) (hd : Represents X h d.path)
    (hclass : IsConj g h ∨ IsConj g⁻¹ h) : range c.path = range d.path := by
  rw [trace_eq_classTrace c hc, trace_eq_classTrace d hd, classTrace_mk X g, classTrace_mk X h]
  rcases hclass with hconj | hconj
  · exact projected_carrier_eq_of_isConj hconj
  · rw [← carrier_inv g]
    exact projected_carrier_eq_of_isConj hconj

/-- For any real length bound, the set of actual simple-geodesic traces
on the supplied surface is finite. -/
theorem finite_short_traces (X : Surface) (R : ℝ) :
    {T : Set X.carrier | ∃ c : SimpleGeodesic X, c.length ≤ R ∧ range c.path = T}.Finite := by
  refine ((finite_bounded_conjugacy_classes X R).image (classTrace X)).subset ?_
  rintro T ⟨c, hc, rfl⟩
  obtain ⟨g, _, hrep, hlen⟩ := simpleGeodesic_length_eq_translation X c
  exact ⟨ConjClasses.mk g, ⟨g, rfl, hlen.symm.trans_le hc⟩, (trace_eq_classTrace c hrep).symm⟩

/-- To supply `Maximum.Marked.finiteShort`, realize each class at the
chart center with its stated length and an injective map to intrinsic traces. -/
theorem finiteShort_of_trace_injective {C : Type*} (lengthAtCenter : C → ℝ)
    (realize : C → SimpleGeodesic X) (hlen : ∀ c, (realize c).length = lengthAtCenter c)
    (htrace : Function.Injective (fun c => range (realize c).path)) (R : ℝ) :
    {c : C | lengthAtCenter c ≤ R}.Finite := by
  apply Set.Finite.of_finite_image (f := fun c : C => range (realize c).path)
  · apply (finite_short_traces X R).subset
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨realize c, (hlen c).trans_le hc, rfl⟩
  · exact htrace.injOn

end Bolza.PaperSkeleton.BersDraft.FiniteTraces

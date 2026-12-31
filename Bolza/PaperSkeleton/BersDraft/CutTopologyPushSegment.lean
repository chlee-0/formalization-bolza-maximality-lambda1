/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreCharts
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCollarRegions
public import Bolza.PaperSkeleton.BersDraft.CutTopologyRadialPush
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPushSegment

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyCoreCharts CutTopologyCollarRegions CutTopologyRadialPush

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

def pushRadius (r : Radial) : Radial :=
  ⟨push r.val, abs_lt.mp (pushInterval_bounds (abs_lt.mpr r.property)
    (mem_pushInterval_end r.val)).2⟩

theorem pushRadius_continuous : Continuous pushRadius :=
  (push_continuous.comp continuous_subtypeVal).subtype_mk _

theorem pushRadius_fixed (r : Radial) (hr : 3 / 2 ≤ |r.val|) : pushRadius r = r :=
  Subtype.ext (push_fixed hr)

private def segmentRadius (r : Radial) (s : pushInterval r.val) : Radial :=
  ⟨s.val, abs_lt.mp (pushInterval_bounds (abs_lt.mpr r.property) s.property).2⟩

private def radialSegmentMap (A : CuffCollars c) (i : Fin 3) (u : Radial × UnitAddCircle)
    (s : pushInterval u.1.val) : X.carrier := ambientChart A i (segmentRadius u.1 s, u.2)

private theorem radialSegmentMap_continuous (A : CuffCollars c) (i : Fin 3)
    (u : Radial × UnitAddCircle) : Continuous (radialSegmentMap A i u) := by
  have hr : Continuous (segmentRadius u.1) := continuous_subtypeVal.subtype_mk _
  exact (ambientChart_openEmbedding A i).continuous.comp (hr.prodMk continuous_const)

/-- The path to the pushed point preserves its angle and never decreases absolute radius. -/
theorem exists_radialPushSegment (A : CuffCollars c) (i : Fin 3) (u : Radial × UnitAddCircle)
    (hu : 1 ≤ |u.1.val|) :
    ∃ S : Set X.carrier, IsConnected S ∧ ambientChart A i u ∈ S ∧
      ambientChart A i (pushRadius u.1, u.2) ∈ S ∧ S ⊆ truncatedCore A ∧
      (1 < |u.1.val| → S ⊆ interior (truncatedCore A)) := by
  have hinterval : IsConnected (pushInterval u.1.val) :=
    isConnected_Icc ((min_le_left _ _).trans (le_max_left _ _))
  letI intervalConnected : ConnectedSpace (pushInterval u.1.val) :=
    isConnected_iff_connectedSpace.mp hinterval
  refine ⟨range (radialSegmentMap A i u), isConnected_range (radialSegmentMap_continuous A i u),
    ⟨⟨u.1.val, mem_pushInterval_start u.1.val⟩, rfl⟩,
    ⟨⟨push u.1.val, mem_pushInterval_end u.1.val⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact (chart_inCore_iff A i _).mpr
      (hu.trans (pushInterval_bounds (abs_lt.mpr u.1.property) s.property).1)
  · rintro hi _ ⟨s, rfl⟩
    rw [← clearAt_one A]
    exact (chart_mem_clearAt_iff A 1 i _).mpr
      (hi.trans_le (pushInterval_bounds (abs_lt.mpr u.1.property) s.property).1)

end Bolza.PaperSkeleton.BersDraft.CutTopologyPushSegment

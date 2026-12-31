/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
import Bolza.ThetaFamily.OrbitSurface.NativeTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutOpenTraceMeasure

open Set MeasureTheory
open PaperSkeleton.Model
open ThetaFamily.OrbitSurface.NativeTransport (quotient_volume)

theorem volume_open_pos (X : Surface) {U : Set X.carrier} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < PaperSkeleton.Model.volume X U := by
  have hm := quotient_volume X
  rw [← hm.map_eq, Measure.map_apply hm.measurable hU.measurableSet]
  obtain ⟨x, hx⟩ := hne
  exact ThinPartAmbientVolume.metricVolume_open_positive X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group) _
    (hU.preimage X.quotient.continuous)
    ⟨X.quotient.symm x, by simpa only [mem_preimage, X.quotient.apply_symm_apply] using hx⟩

/-- A closed representative of an open face contains its closure. Full
support rules out any open part of the face outside the representative. -/
theorem open_trace_closure_subset {X : Surface} {U K : Set X.carrier}
    (hU : IsOpen U) (hK : IsClosed K) (htrace : K =ᵐ[PaperSkeleton.Model.volume X] U) :
    closure U ⊆ K := by
  have hn : PaperSkeleton.Model.volume X (U \ K) = 0 := by
    have hgood : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∉ U \ K := by
      filter_upwards [htrace] with x hx
      exact fun h => h.2 (hx.mpr h.1)
    simpa only [not_not, setOf_mem_eq] using (ae_iff.mp hgood)
  apply closure_minimal _ hK
  intro x hx
  by_contra hx'
  exact (ne_of_gt (volume_open_pos X (hU.sdiff hK) ⟨x, hx, hx'⟩)) hn

/-- The part of the closed representative outside the open face is null. -/
theorem closed_trace_sdiff_null {X : Surface} {U K : Set X.carrier}
    (htrace : K =ᵐ[PaperSkeleton.Model.volume X] U) :
    PaperSkeleton.Model.volume X (K \ U) = 0 := by
  have hgood : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∉ K \ U := by
    filter_upwards [htrace] with x hx
    exact fun h => h.2 (hx.mp h.1)
  simpa only [not_not, setOf_mem_eq] using (ae_iff.mp hgood)

end Bolza.TorusTwoHoledCutOpenTraceMeasure

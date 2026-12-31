/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshCore
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.BersDraft.NullTrace
import Bolza.PaperSkeleton.GenusArea
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutMeshArea

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologySideArea (native_volume_ne_top)
open TorusTwoHoledCutMeshCore
open scoped BigOperators ENNReal

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

theorem sideArea_pos (D : Pieces c₀ α) (k : Fin D.count) :
    0 < (PaperSkeleton.Model.volume S.val).real (D.side k) := by
  let X := S.val
  have hv : PaperSkeleton.Model.volume X =
      ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
    ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback
  have hp : 0 < PaperSkeleton.Model.volume X (D.side k) := by
    rw [hv]
    exact ThinPartSourceVolume.metricVolume_open_positive X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback (D.side k) (D.sideOpen k)
      (D.sideConnected k).nonempty
  exact ENNReal.toReal_pos (ne_of_gt hp) (native_volume_ne_top X (D.side k))

/-- Both removed traces are null, so the open sides exhaust the area of
the original genus-two surface. -/
theorem sideArea_sum (D : Pieces c₀ α) :
    (∑ k, (PaperSkeleton.Model.volume S.val).real (D.side k)) = 4 * Real.pi := by
  let X := S.val
  let removed := range c₀.path ∪ range α.path
  have hnull : PaperSkeleton.Model.volume X removed = 0 := by
    have h₀ := PaperSkeleton.BersDraft.NullTrace.simpleGeodesic_trace_null c₀
    have hα := PaperSkeleton.BersDraft.NullTrace.simpleGeodesic_trace_null α
    have hle := measure_union_le (μ := PaperSkeleton.Model.volume X) (range c₀.path) (range α.path)
    rw [h₀, hα, add_zero] at hle
    exact le_antisymm hle zero_le
  have hm : MeasurableSet removed :=
    (isCompact_range c₀.path.continuous).isClosed.measurableSet.union
      (isCompact_range α.path.continuous).isClosed.measurableSet
  have htotal : PaperSkeleton.Model.volume X removedᶜ = PaperSkeleton.Model.volume X univ := by
    rw [measure_compl hm (native_volume_ne_top X _), hnull, tsub_zero]
  have hu := measure_iUnion (μ := PaperSkeleton.Model.volume X) D.sideDisjoint
    (fun k => (D.sideOpen k).measurableSet)
  rw [D.cover] at hu
  change PaperSkeleton.Model.volume X removedᶜ = _ at hu
  rw [htotal, tsum_fintype] at hu
  change (∑ k, (PaperSkeleton.Model.volume X (D.side k)).toReal) = _
  rw [← ENNReal.toReal_sum (fun k _ => native_volume_ne_top X (D.side k)), ← hu]
  change area X = _
  rw [PaperSkeleton.GenusArea.area_of_genus X 2 S.property]
  norm_num

end Bolza.TorusTwoHoledCutMeshArea

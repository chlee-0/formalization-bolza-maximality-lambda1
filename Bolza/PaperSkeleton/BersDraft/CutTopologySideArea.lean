/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces
import Bolza.PaperSkeleton.BersDraft.NullTrace
import Bolza.PaperSkeleton.GenusArea
import Bolza.ThinPartCellAreaCount
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySideArea

open Set Topology MeasureTheory Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open scoped ENNReal BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}

/-- Native area of the component of the original geodesic complement. -/
def sideArea (C : CutCore A) (k : Fin C.count) : ℝ :=
  (Model.volume X).real (side C k)

private theorem nativeVolume_eq (X : Surface) :
    Model.volume X = ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
  ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback

theorem native_volume_ne_top (X : Surface) (s : Set X.carrier) :
    Model.volume X s ≠ ∞ := by
  have hall : Model.volume X univ ≠ ∞ := by
    rw [nativeVolume_eq, ThinPartSourceVolume.total_volume X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback]
    letI nativeCompact : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
      X.quotient.symm.compactSpace
    exact ThinPartCellAreaCount.quotient_area_ne_top X.group X.disjoint UpperHalfPlane.I
  exact ne_of_lt ((measure_mono (subset_univ s)).trans_lt (lt_top_iff_ne_top.mpr hall))

theorem sideArea_pos (C : CutCore A) (k : Fin C.count) : 0 < sideArea C k := by
  have hp : 0 < Model.volume X (side C k) := by
    rw [nativeVolume_eq]
    exact ThinPartSourceVolume.metricVolume_open_positive X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback (side C k) (side_open C k)
      (side_connected C k).nonempty
  exact ENNReal.toReal_pos (ne_of_gt hp) (native_volume_ne_top X (side C k))

private theorem volume_cuffComplement :
    Model.volume X (cuffComplement c) = Model.volume X univ := by
  have hz : Model.volume X (⋃ i, range (c i).path) = 0 :=
    measure_iUnion_null (fun i => NullTrace.simpleGeodesic_trace_null (c i))
  have hm : MeasurableSet (⋃ i, range (c i).path) :=
    MeasurableSet.iUnion (fun i => (isCompact_range (c i).path.continuous).isClosed.measurableSet)
  change Model.volume X (⋃ i, range (c i).path)ᶜ = Model.volume X univ
  rw [measure_compl hm (native_volume_ne_top X _), hz, tsub_zero]

/-- The open sides exhaust native area because all three removed cuffs are null. -/
theorem sideArea_sum (Y : GenusTwo) {d : Fin 3 → SimpleGeodesic Y.val}
    {B : CuffCollars d} (C : CutCore B) : ∑ k, sideArea C k = 4 * Real.pi := by
  have hu := measure_iUnion (μ := Model.volume Y.val) (side_disjoint C)
    (fun k => (side_open C k).measurableSet)
  rw [side_union C, volume_cuffComplement, tsum_fintype] at hu
  change (∑ k, (Model.volume Y.val (side C k)).toReal) = _
  rw [← ENNReal.toReal_sum (fun k _ => native_volume_ne_top Y.val (side C k)), ← hu]
  change area Y.val = _
  rw [GenusArea.area_of_genus Y.val 2 Y.property]
  norm_num

end Bolza.PaperSkeleton.BersDraft.CutTopologySideArea

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftBase
import Bolza.ThinPartCellPartition
import Bolza.CurveTopology
import Bolza.WPNativeCoverMeasureTransport

/-! The native Dirichlet cell pushes forward to the Gram measure of the marked curve. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftCellMeasure

open GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SigmaLiftBase (nativeVolume)
open ThinPartNativeDirichlet (cell)
open ThinPartEmbeddedCollar (Ambient ambientProjection)
open scoped UpperHalfPlane

theorem cell_measurePreserving {N : Normalization}
    (B : BiholomorphicComparison (octagonQuotient N)) (x : ℍ) :
    MeasurePreserving (geometry B).projection
      (volume.restrict (cell (geometry B).group x)) (nativeVolume B) := by
  let G := geometry B
  letI := CurveTopology.compact_space
  letI : CompactSpace (Ambient G.group) := G.quotient.symm.compactSpace
  have hp := ThinPartCellPartition.cell_projection_measurePreserving G.group G.disjoint x
  have hq : MeasurePreserving (G.quotient : Ambient G.group → Space)
      (ThinPartAmbientVolume.metricVolume G.group G.disjoint) (nativeVolume B) :=
    WPNativeCoverMeasureTransport.source_measure_preserving G.group G.disjoint
      G.projection G.quotient G.projection_eq G.metric G.localDiffeo G.pullback
  have he : G.quotient ∘ ambientProjection G.group = G.projection :=
    funext G.projection_eq
  change MeasurePreserving G.projection (volume.restrict (cell G.group x)) (nativeVolume B)
  rw [← he]
  refine ⟨hq.measurable.comp hp.measurable, ?_⟩
  rw [← Measure.map_map hq.measurable hp.measurable, hp.map_eq, hq.map_eq]

end Bolza.SpectralTrace.SigmaLiftCellMeasure

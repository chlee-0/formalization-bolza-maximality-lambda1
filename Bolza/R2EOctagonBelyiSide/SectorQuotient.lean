/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Compact
public import Bolza.R2EOctagonBelyiSide.SectorGluing

/-! The topological quotient of the compact sector by its exact gluing relation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorQuotient

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Compact (cell_subset_ball)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2EOctagonBelyiSide.SectorCell (sector_subset_cell)
open Bolza.R2EOctagonBelyiSide.SectorGluing
open Bolza.R2EOctagonBelyiSide.TriangleSector

theorem doubledSector_compact : IsCompact doubledSector := by
  have hm : Continuous modulusSq := Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe
  have hx : Continuous (fun z : ℍ => 2 * z.re) := continuous_const.mul UpperHalfPlane.continuous_re
  have hc : IsClosed doubledSector :=
    (isClosed_le hx.abs (continuous_const.mul (hm.sub continuous_const))).inter
      (isClosed_le hm continuous_const)
  exact (isCompact_closedBall Points.center (Real.arcosh 10)).of_isClosed_subset hc
    (sector_subset_cell.trans cell_subset_ball)

def sectorProjection : doubledSector → TriangleQuotient := fun z => pTriangle (z : ℍ)

theorem sectorProjection_quotient : IsQuotientMap sectorProjection := by
  letI compactSector : CompactSpace doubledSector := isCompact_iff_compactSpace.mp doubledSector_compact
  have hc : Continuous sectorProjection :=
    pTriangle_isOpenQuotientMap.continuous.comp IsEmbedding.subtypeVal.continuous
  apply hc.isClosedMap.isQuotientMap hc
  intro y
  obtain ⟨z, hz, he⟩ := doubledSector_surjects (mem_univ y)
  exact ⟨⟨z, hz⟩, he⟩

abbrev GluedSector := Quotient (Setoid.ker sectorProjection)

theorem gluedSector_eq_iff (z w : doubledSector) :
    (Quotient.mk'' z : GluedSector) = Quotient.mk'' w ↔ gluing (z : ℍ) (w : ℍ) := by
  rw [Quotient.eq]
  exact sector_orbit_iff_gluing z.property w.property

/-- The sector gluing gives the topology of the actual triangle orbit space. -/
def gluedSectorHomeomorph : GluedSector ≃ₜ TriangleQuotient :=
  Topology.IsQuotientMap.homeomorph
    (f := ⟨sectorProjection, sectorProjection_quotient.continuous⟩) sectorProjection_quotient

theorem gluedSectorHomeomorph_mk (z : doubledSector) :
    gluedSectorHomeomorph (Quotient.mk'' z) = pTriangle (z : ℍ) :=
  rfl

end Bolza.R2EOctagonBelyiSide.SectorQuotient

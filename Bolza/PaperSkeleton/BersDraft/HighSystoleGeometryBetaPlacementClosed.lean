/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFamilyBanks
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChordSamples
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAnchorLift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPlacementClosed

open Set Model Geodesics
open ClosedGeodesicsHomotopy
open TorusTwoHoledCutBeta TorusTwoHoledGeomMinimum
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon ThinPartNativeHalfspaces
open HighSystoleGeometryBetaFamilyBanks HighSystoleGeometryBetaAnchorLift
open HighSystoleGeometryBetaBankConnection HighSystoleGeometryBetaWallChamber
open HighSystoleGeometryBetaWallReadout HighSystoleGeometryBetaAxisNeighborhood
open HighSystoleGeometryBetaChordSamples
open PeakTraceLemmasWallContact (score)
open scoped UpperHalfPlane

private theorem anchors_in_certified_complement {X : Surface} (β : SimpleGeodesic X)
    (hc : IsPreconnected (range β.path)ᶜ) {y : X.carrier} (hy : y ∉ range β.path)
    (A : Collars (fun _ : Fin 1 => β)) (L : X.group → GeodesicLine)
    (hL : (⋃ i, (L i).carrier) = X.projection ⁻¹' range β.path) (b : Bool) :
    ∃ z u : ℍ, X.projection z = y ∧
      X.projection u ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b)) ∧
      ∀ i, 0 < score (L i) z * score (L i) u := by
  let p : Ioo (0 : ℝ) 2 × UnitAddCircle := (⟨1, by norm_num⟩, 0)
  obtain ⟨u, hu⟩ := projection_surjective X (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b) p)
  have ho : X.projection u ∉ range β.path := by
    have h := (halfMap_mem_clearAt A (le_rfl : (0 : ℝ) ≤ 0) (d := 0) (0, b) p).mpr p.1.property.1
    rw [clearAt_zero] at h
    intro hn
    apply h
    refine mem_iUnion.mpr ⟨0, ?_⟩
    change halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b) p ∈ range β.path
    rwa [← hu]
  obtain ⟨z, hz, hp⟩ := exists_anchor_lift_in_component X β.path hc ho hy
  exact ⟨z, u, hz, ⟨p, hu.symm⟩, same_scores_of_lifted_component β L hL ho hp⟩

/-- Bank placement uses the actual primitive axes. Once they join the
two half-collars, the same placement exists for any enumeration of
the lifted geodesic walls in the registered statement. -/
theorem betaBankLiftPlacement : BetaBankLiftPlacement := by
  classical
  intro S c₀ β x p hp hf hc hdp hdβ A L hL
  obtain ⟨g, D, z, hg, hnc, hβ, hz, hsep, hsame⟩ := exists_anchor_wall_signs c₀ β p hp hf hc hdp hdβ
  obtain ⟨W, hW⟩ := exists_axis_walls D
  have hWalls : (⋃ i, (W i).carrier) = S.val.projection ⁻¹' range β.path :=
    (iUnion_congr hW).trans (cuff_preimage_of_axis β hβ)
  have hy : c₀.path 0 ∉ range β.path := fun h => Set.disjoint_left.mp hdβ h (mem_range_self 0)
  have hzβ (b : Bool) : S.val.projection (z b) ∉ range β.path := by rw [hz]; exact hy
  obtain ⟨u, d, hu, hs⟩ := exists_canonical_collar_samples D A hg hnc hβ W hW z hzβ hsep hsame
  have hβc := preconnected_of_lifted_bank_scores β A W hWalls (fun b => z (d b)) u
    ((hz (d false)).trans (hz (d true)).symm) hu hs
  choose z' u' hz' hu' hs' using anchors_in_certified_complement β hβc hy A L hL
  exact ⟨z', u', hz', hu', hs'⟩

/-- Existence of the second disjoint family now uses just the embedded
cross-partition construction in the double cut. -/
theorem betaFamilyNonempty_of_crossPartition (h : CrossPartitionLoop) : BetaFamilyNonempty :=
  betaFamilyNonempty_of_lifted_banks h betaBankLiftPlacement

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPlacementClosed

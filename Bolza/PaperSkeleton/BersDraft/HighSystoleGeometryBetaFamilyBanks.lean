/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutBeta
public import Bolza.TorusTwoHoledCutIndexedCollars
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaBankConnection
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAnchorLift
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWalls
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFamilyBanks

open Set Model Geodesics ClosedGeodesicsHomotopy
open TorusTwoHoledCutBeta TorusTwoHoledGeomMinimum
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedHalfTubes TorusTwoHoledCutIndexedCollars
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon ThinPartNativeHalfspaces
open HighSystoleGeometryBetaAnchorLift HighSystoleGeometryBetaBankConnection
open HighSystoleGeometryBetaWallChamber HighSystoleGeometryBetaWalls
open scoped UpperHalfPlane

/-- The local placement still required after tightening the partition loop.
Both proposed bank lifts must share all strict wall signs with a lift of
the marked point on the first old cuff. -/
def BetaBankLiftPlacement : Prop :=
  ∀ (S : GenusTwo) (c₀ β : SimpleGeodesic S.val) {x : S.val.carrier} (p : Path x x),
    InjOn p {t : unitInterval | (t : ℝ) < 1} →
    FreeHomotopic S.val p β.path → IsPreconnected (range p)ᶜ →
    Disjoint (range p) (range c₀.path) → Disjoint (range β.path) (range c₀.path) →
    ∀ (A : Collars (fun _ : Fin 1 => β)) (L : S.val.group → GeodesicLine),
      (⋃ i, (L i).carrier) = S.val.projection ⁻¹' range β.path →
      ∃ z u : Bool → ℍ, (∀ b, S.val.projection (z b) = c₀.path 0) ∧
        (∀ b, S.val.projection (u b) ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b))) ∧
        ∀ b i, 0 < affineScore (L i) (coordinates (z b)) *
          affineScore (L i) (coordinates (u b))

private theorem choose_single_collar {X : Surface} (β : SimpleGeodesic X) :
    Nonempty (Collars (fun _ : Fin 1 => β)) :=
  exists_collars _ (fun i j hij => (hij (Subsingleton.elim i j)).elim)

/-- Tightening the partition loop only requires the placement of the two
lifted bank samples. The collar and the family of lifted walls exist
independently of the mesh used to obtain the partition loop. -/
theorem betaFamilyNonempty_of_lifted_banks
    (hLoop : CrossPartitionLoop) (hPlace : BetaBankLiftPlacement) : BetaFamilyNonempty := by
  intro S c₀ α hd hc
  obtain ⟨x, p, he, hs, hd₀, hdα, hn₀, hnα, U, V, hU, hV, hcover, hbank⟩ :=
    hLoop S c₀ α hd hc
  have hp := preconnected_after_regluing hU hV hcover hbank
    ⟨c₀.path 0, Or.inl (mem_range_self 0)⟩
    (Set.disjoint_left.mpr (fun _ h hh => h.elim
      (fun h₀ => Set.disjoint_left.mp hd₀ hh h₀) (fun hα => Set.disjoint_left.mp hdα hh hα)))
  obtain ⟨β, hβ, hβ₀, hβα⟩ := straighten_avoiding_pair c₀ α p he hs hd₀ hdα hn₀ hnα
  obtain ⟨A⟩ := choose_single_collar β
  obtain ⟨L, hL⟩ := exists_lifted_cuff_walls β
  obtain ⟨z, u, hz, hu, hscore⟩ := hPlace S c₀ β p hs hβ hp hd₀ hβ₀ A L hL
  exact ⟨β, hβ₀, hβα,
    preconnected_of_lifted_bank_scores β A L hL z u ((hz false).trans (hz true).symm) hu hscore⟩

private theorem anchors_of_connected_target {S : GenusTwo} (c₀ β : SimpleGeodesic S.val)
    (hβ : IsPreconnected (range β.path)ᶜ)
    (hd : Disjoint (range β.path) (range c₀.path))
    (A : Collars (fun _ : Fin 1 => β)) (L : S.val.group → GeodesicLine)
    (hL : (⋃ i, (L i).carrier) = S.val.projection ⁻¹' range β.path)
    (b : Bool) :
    ∃ z u : ℍ, S.val.projection z = c₀.path 0 ∧
      S.val.projection u ∈ range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b)) ∧
      ∀ i, 0 < affineScore (L i) (coordinates z) * affineScore (L i) (coordinates u) := by
  let p : Ioo (0 : ℝ) 2 × UnitAddCircle := (⟨1, by norm_num⟩, 0)
  obtain ⟨u, hu⟩ := projection_surjective S.val (halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b) p)
  have hu' : S.val.projection u ∉ range β.path := by
    have h := (halfMap_mem_clearAt A (le_rfl : (0 : ℝ) ≤ 0) (d := 0) (0, b) p).mpr p.1.property.1
    rw [TorusTwoHoledCutIndexedBands.clearAt_zero] at h
    intro hn
    apply h
    refine mem_iUnion.mpr ⟨0, ?_⟩
    change halfMap A (le_rfl : (0 : ℝ) ≤ 0) (0, b) p ∈ range β.path
    rwa [← hu]
  have hy : c₀.path 0 ∉ range β.path :=
    fun hc => Set.disjoint_left.mp hd hc (mem_range_self 0)
  obtain ⟨z, hz, hp⟩ := exists_anchor_lift_in_component S.val β.path hβ hu' hy
  exact ⟨z, u, hz, ⟨p, hu.symm⟩, same_scores_of_lifted_component β L hL hu' hp⟩

/-- The former ambient-straightening input supplies the local placement.
This implication verifies that the reduction introduces no new demand
on the former supplier. -/
theorem betaBankLiftPlacement_of_ambient
    (hAmbient : EmbeddedStraighteningHomeomorph) : BetaBankLiftPlacement := by
  classical
  intro S c₀ β x p hs hhom hp _ hd A L hL
  obtain ⟨e, he⟩ := hAmbient S β p hs hhom
  have himage : e '' (range p)ᶜ = (range β.path)ᶜ := by
    rw [image_compl_eq e.bijective, he]
  have hc : IsPreconnected (range β.path)ᶜ :=
    himage ▸ hp.image e e.continuous.continuousOn
  choose z u hz hu hs' using anchors_of_connected_target c₀ β hc hd A L hL
  exact ⟨z, u, hz, hu, hs'⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFamilyBanks

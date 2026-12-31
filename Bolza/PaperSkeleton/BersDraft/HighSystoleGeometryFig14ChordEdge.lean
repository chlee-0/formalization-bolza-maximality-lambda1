/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakTriple.SpokeDevelop
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorDeck
import Bolza.HyperellipticQuotientG9SeparatorCompanionLiftedCuff
import Bolza.PeakTraceLemmasLineChord
import Mathlib.Tactic.Linarith
import Bolza.PeakSchmutzLiftedCuffContact

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryFig14ChordEdge

open Set ThinPartNativeHalfspaces
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.HyperbolicPolygons.Lines (GeodesicLine geodesicLine_parametrization)
open Hyperelliptic (Hyperelliptic)
open HyperellipticQuotientBasic (fixedPoints project project_ι)
open HyperellipticQuotientBranchArc (BranchArc)
open HyperellipticQuotientBranchChart (BranchChart exists_branch_chart)
open HyperellipticQuotientBranchProjection (projectCover)
open Bolza.HyperellipticQuotientG9SeparatorCompanionLiftedCuff (exists_wall_containing_cuff_path)
open Bolza.PeakTriple.SpokeDevelop (Edge)
open Bolza.PeakTraceLemmasLineChord (chord_eq_line_segment)
open HighSystoleGeometryFig14BankEdgeEntry (edge_from_fixed_lift)
open scoped UpperHalfPlane

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- The chord underlying a developed edge, including its endpoints. -/
theorem arc_range_of_edge {x y : HyperellipticQuotientBasic.Space h}
    {A : BranchArc h x y} {p q : ℍ} (E : Edge A p q) :
    range A.path = projectCover h '' range (pathPoint p q) := by
  have hseg := chord_eq_line_segment E.line E.unit_speed A.positive.le
  rw [E.start, E.finish] at hseg
  rw [hseg]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨E.line (A.length * (t : ℝ)), ⟨_, ⟨mul_nonneg A.positive.le t.property.1,
      mul_le_of_le_one_right A.positive.le t.property.2⟩, rfl⟩, E.projects t⟩
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    let t : unitInterval :=
      ⟨r / A.length, div_nonneg hr.1 A.positive.le, (div_le_one A.positive).mpr hr.2⟩
    have ht : A.length * (t : ℝ) = r := mul_div_cancel₀ r A.positive.ne'
    exact ⟨t, (E.projects t).symm.trans (congrArg (fun s => projectCover h (E.line s)) ht)⟩

private theorem chord_wall (c : SimpleGeodesic X.val) {p q : ℍ}
    (hc : range (pathPoint p q) ⊆ X.val.projection ⁻¹' range c.path) :
    ∃ F : GeodesicLine, p ∈ F.carrier ∧ q ∈ F.carrier ∧
      F.carrier ⊆ X.val.projection ⁻¹' range c.path := by
  let A : Path p q :=
    ⟨⟨pathPoint p q, pathPoint_continuous p q⟩, pathPoint_start p q, pathPoint_end p q⟩
  obtain ⟨W, j, _, hj⟩ := exists_wall_containing_cuff_path c A hc
  exact ⟨W.line j, hj ⟨0, A.source⟩, hj ⟨1, A.target⟩, fun z hz => (W.mem_iff z).mpr ⟨j, hz⟩⟩

/-- Place the full native support through the two developed endpoints. -/
theorem wall_of_edge {x y : HyperellipticQuotientBasic.Space h}
    {A : BranchArc h x y} {p q : ℍ} (E : Edge A p q) (c : SimpleGeodesic X.val)
    (htrace : project h ⁻¹' range A.path = range c.path) :
    ∃ F : GeodesicLine, p ∈ F.carrier ∧ q ∈ F.carrier ∧
      F.carrier ⊆ X.val.projection ⁻¹' range c.path := by
  apply chord_wall c
  intro z hz
  change X.val.projection z ∈ range c.path
  rw [← htrace, arc_range_of_edge E]
  exact mem_image_of_mem (projectCover h) hz

/-- A shortest half-period chord on the native trace develops the
original arc in its stored orientation. The initial branch turn
corrects the direction of the anchored development when necessary. -/
theorem edge_of_cuff_chord {x y : X.val.carrier}
    (A : BranchArc h (project h x) (project h y)) (hx : x ∈ fixedPoints h)
    (hy : y ∈ fixedPoints h) (c : SimpleGeodesic X.val)
    (htrace : project h ⁻¹' range A.path = range c.path) {p q : ℍ}
    (hp : X.val.projection p = x)
    (hc : range (pathPoint p q) ⊆ X.val.projection ⁻¹' range c.path)
    (hlen : dist p q = A.length) : Nonempty (Edge A p q) := by
  obtain ⟨v, _, ⟨E⟩⟩ := edge_from_fixed_lift A hx hy hp
  obtain ⟨L, hpL, hvL, hL⟩ := wall_of_edge E c htrace
  obtain ⟨M, hpM, hqM, hM⟩ := chord_wall c hc
  have he := Bolza.PeakSchmutzLiftedCuffContact.carrier_eq c M L
    (fun _ hz => hM hz) (fun _ hz => hL hz) hpM hpL
  have hqL : q ∈ L.carrier := he ▸ hqM
  obtain ⟨G, hG, _, hGL, _⟩ := geodesicLine_parametrization L
  obtain ⟨s, hs⟩ : p ∈ range G := hGL.symm ▸ hpL
  obtain ⟨r, hr⟩ : q ∈ range G := hGL.symm ▸ hqL
  obtain ⟨t, ht⟩ : v ∈ range G := hGL.symm ▸ hvL
  have hd := hlen.trans (Bolza.PeakTriple.Fig18SpokeDistances.edge_distance E).symm
  rw [← hs, ← hr, ← ht, hG.dist_eq, hG.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  rcases abs_eq_abs.mp hd with hsign | hsign
  · have hrt : r = t := by linarith only [hsign]
    exact ⟨⟨E.line, E.unit_speed, E.start,
      E.finish.trans (ht.symm.trans ((congrArg G hrt.symm).trans hr)), E.projects⟩⟩
  · obtain ⟨U⟩ := exists_branch_chart h p (hp.symm ▸ hx)
    have turn_at (z : ℍ) (hz : G s = z) (V : BranchChart h z) :
        V.turn (G t) = G (2 * s - t) := by
      subst z
      exact HyperellipticQuotientSectorDeck.turn_line_reflect G hG s V t
    have hq := turn_at p hs U
    have hrt : 2 * s - t = r := by linarith only [hsign]
    rw [hrt, hr, ht] at hq
    refine ⟨⟨U.turn ∘ E.line, U.turn.isometry.comp E.unit_speed,
      (congrArg U.turn E.start).trans U.center_fixed, (congrArg U.turn E.finish).trans hq, ?_⟩⟩
    intro u
    change project h (X.val.projection (U.turn (E.line (A.length * (u : ℝ))))) = A.path u
    rw [U.projects_turn, project_ι]
    exact E.projects u

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryFig14ChordEdge

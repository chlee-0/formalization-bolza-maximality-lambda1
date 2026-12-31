/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.CommutatorBoundary
public import Bolza.PeakTriple.TorusDescent
public import Bolza.PaperSkeleton.MetricPants.CutPieceCover
public import Bolza.PaperSkeleton.MetricPants.FermiStrips

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.CutFrontierOrbit

open Set Topology
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesics (AxisData)
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_continuous projection_invariant)
open Bolza.PaperSkeleton.Straightening.Carriers (carrier)
open Bolza.PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open Bolza.PaperSkeleton.MetricPants.LiftedSides
open Bolza.PaperSkeleton.MetricPants.CutPieceCover (deckSubgroup)
open Bolza.PaperSkeleton.MetricPants.FermiStrips
open Bolza.PeakTriple.TorusDescent (walls)

variable {X : Surface} {S : Set X.carrier} {z : ℍ}

private theorem frontier_projection (hS : IsOpen S) :
    frontier (piece X S z) ⊆ X.projection ⁻¹' frontier S := by
  intro w hw
  have hcl : X.projection w ∈ closure S :=
    closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact piece_mem_projects hv)
      (image_closure_subset_closure_image (projection_continuous X)
        (mem_image_of_mem _ hw.1))
  refine ⟨hcl, ?_⟩
  rw [hS.interior_eq]
  intro hs
  have hw' : w ∈ piece X S w := mem_connectedComponentIn hs
  obtain ⟨v, hvw, hvz⟩ := (mem_closure_iff_nhds.mp hw.1) _
    ((piece_open hS).mem_nhds hw')
  have hC : piece X S z = piece X S w :=
    (connectedComponentIn_eq hvz).trans (connectedComponentIn_eq hvw).symm
  exact hw.2 ((piece_open hS).interior_eq.symm ▸ (hC.symm ▸ hw'))

private theorem half_tube_subset {m : X.group} (a : AxisData X m) (r : ℝ) (s : Bool) :
    chart a '' (Ioo (-r) r ×ˢ (univ : Set ℝ)) ⊆ carrier m ∪ half a r s ∪ half a r (!s) := by
  rintro _ ⟨⟨u, t⟩, ⟨⟨hu₀, hu₁⟩, _⟩, rfl⟩
  rcases lt_trichotomy u 0 with hn | hz | hp
  · have h : chart a (u, t) ∈ half a r false := ⟨(u, t), ⟨⟨hu₀, hn⟩, mem_univ _⟩, rfl⟩
    cases s
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · exact Or.inl (Or.inl ((chart_carrier a _).mpr hz))
  · have h : chart a (u, t) ∈ half a r true := ⟨(u, t), ⟨⟨hp, hu₁⟩, mem_univ _⟩, rfl⟩
    cases s
    · exact Or.inr h
    · exact Or.inl (Or.inr h)

private theorem translated_half_enters_piece {m : X.group} (a : AxisData X m)
    (η : SimpleGeodesic X) {r : ℝ} (hr : 0 < r) (s : Bool)
    (hproj : X.projection '' carrier m = range η.path)
    (hsep : Disjoint S (range η.path))
    (hin : X.projection '' half a r s ⊆ S)
    (hout : Disjoint S (X.projection '' half a r (!s)))
    (k : X.group) {u : ℍ} (hu : u ∈ carrier m)
    (hw : (k : ℍ ≃ᵢ ℍ) u ∈ closure (piece X S z)) :
    (k : ℍ ≃ᵢ ℍ) '' half a r s ⊆ piece X S z := by
  let C := piece X S z
  let f : ℍ ≃ᵢ ℍ := k
  let N := chart a '' (Ioo (-r) r ×ˢ (univ : Set ℝ))
  change f '' half a r s ⊆ C
  have hN : IsOpen N := (chart a).isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  have huN : u ∈ N := by
    let v := (chart a).symm u
    have h : (chart a) v = u := (chart a).apply_symm_apply u
    have hv₀ := (chart_carrier a v).mp (h.symm ▸ hu)
    refine ⟨v, ?_, h⟩
    exact ⟨by rw [hv₀]; exact ⟨neg_lt_zero.mpr hr, hr⟩, mem_univ _⟩
  have hfN : IsOpen (f '' N) := by
    simpa only [IsometryEquiv.coe_toHomeomorph] using f.toHomeomorph.isOpenMap N hN
  have hnear : f '' N ∈ 𝓝 (f u) := hfN.mem_nhds (mem_image_of_mem f huN)
  obtain ⟨w, hwN, hwC⟩ := (mem_closure_iff_nhds.mp hw) _ hnear
  obtain ⟨v, hv, hvw⟩ := hwN
  have hfvC : f v ∈ C := by
    rw [hvw]
    exact hwC
  have hvS : X.projection v ∈ S := by
    have he : X.projection ((k : ℍ ≃ᵢ ℍ) v) ∈ S := piece_mem_projects hfvC
    rwa [projection_invariant X k v] at he
  have hvB : v ∈ half a r s := by
    rcases half_tube_subset a r s hv with (hK | hB) | hB
    · exact (disjoint_left.mp hsep hvS (hproj ▸ mem_image_of_mem _ hK)).elim
    · exact hB
    · exact (disjoint_left.mp hout hvS (mem_image_of_mem _ hB)).elim
  have hc : IsPreconnected (f '' half a r s) :=
    (half_connected a hr s).isPreconnected.image f f.continuous.continuousOn
  rw [show C = piece X S (f v) from connectedComponentIn_eq hfvC]
  refine hc.subset_connectedComponentIn (mem_image_of_mem _ hvB) ?_
  rintro _ ⟨w, hw, rfl⟩
  change X.projection ((k : ℍ ≃ᵢ ℍ) w) ∈ S
  rw [projection_invariant]
  exact hin (mem_image_of_mem _ hw)

/-- A single incident point on the marked axis suffices. Once the
native collar has been assigned to its two sides, every frontier
point comes from that axis by a deck motion preserving the piece. -/
theorem frontier_subset_marked_wall_orbit {m : X.group} (a : AxisData X m)
    (η : SimpleGeodesic X) (hS : IsOpen S) (hfront : frontier S ⊆ range η.path)
    (hsep : Disjoint S (range η.path)) (hproj : X.projection '' carrier m = range η.path)
    {r : ℝ} (hr : 0 < r) (s : Bool) (hin : X.projection '' half a r s ⊆ S)
    (hout : Disjoint S (X.projection '' half a r (!s)))
    (hincident : (carrier m ∩ closure (piece X S z)).Nonempty) :
    frontier (piece X S z) ⊆ walls (deckSubgroup X (piece X S z)) (carrier m) := by
  obtain ⟨v, hvK, hvC⟩ := hincident
  have hid : ((1 : X.group) : ℍ ≃ᵢ ℍ) '' half a r s ⊆ piece X S z :=
    translated_half_enters_piece a η hr s hproj hsep hin hout 1 hvK hvC
  have hself : half a r s ⊆ piece X S z := fun u hu => hid ⟨u, hu, rfl⟩
  intro w hw
  have hwη : X.projection w ∈ range η.path := hfront (frontier_projection hS hw)
  rw [← hproj] at hwη
  obtain ⟨u, hu, hprojw⟩ := hwη
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X u w).mp hprojw
  have hw' : (k : ℍ ≃ᵢ ℍ) u ∈ closure (piece X S z) := by
    rw [hk]
    exact hw.1
  have hmove := translated_half_enters_piece a η hr s hproj hsep hin hout k hu hw'
  obtain ⟨p, hp⟩ := (half_connected a hr s).nonempty
  have hstab := fiber_motion_mem k (hself hp) (hmove (mem_image_of_mem _ hp)) rfl
  let j : deckSubgroup X (piece X S z) := ⟨(k : ℍ ≃ᵢ ℍ), ⟨k, hstab, rfl⟩⟩
  exact mem_iUnion.mpr ⟨j, ⟨u, hu, hk⟩⟩

end Bolza.PeakTriple.CutFrontierOrbit

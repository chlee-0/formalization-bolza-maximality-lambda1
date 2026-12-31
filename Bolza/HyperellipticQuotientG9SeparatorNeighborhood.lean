/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorEmbeddedPeriods
public import Bolza.HyperellipticQuotientG9SeparatorTorusSides
import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorNeighborhood

open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorTorusSides
open HyperellipticQuotientG9SeparatorEmbeddedPeriods

variable {X : GenusTwo}

/-- Data of the compact regular neighborhood before straightening. -/
structure SpineNeighborhood (P : CrossingPair X) where
  region : Set X.val.carrier
  compact : IsCompact region
  torus : TorusModel (X := X) region
  denseInterior : closure (interior region) = region
  contains : P.trace ⊆ interior region
  base : X.val.carrier
  boundary : Path base base
  frontier_eq : range boundary = frontier region
  embedded : InjOn boundary {t | (t : ℝ) < 1}

theorem SpineNeighborhood.boundary_subset {P : CrossingPair X} (N : SpineNeighborhood P) :
    range N.boundary ⊆ N.region := by
  rw [N.frontier_eq]
  exact frontier_subset_closure.trans N.compact.isClosed.closure_eq.subset

/-- Local surface statement for the crossing disk and its two bands.
For the oriented boundary of the sewn bands the word is the commutator
of the chosen embedded based periods. -/
def NarrowCommutatorNeighborhood (X : GenusTwo) : Prop :=
  ∀ (P : CrossingPair X) (a b : Path P.center P.center) (U : Set X.val.carrier),
    range a = range P.first.path → range b = range P.second.path →
    InjOn a {t | (t : ℝ) < 1} → InjOn b {t | (t : ℝ) < 1} →
    IsOpen U → P.trace ⊆ U →
    ∃ N : SpineNeighborhood P, N.region ⊆ U ∧
      FreeHomotopic X.val (((a.trans b).trans a.symm).trans b.symm) N.boundary

theorem exists_essential_neighborhood_of_upstream (P : CrossingPair X)
    (hnarrow : NarrowCommutatorNeighborhood X) {U : Set X.val.carrier}
    (hU : IsOpen U) (hP : P.trace ⊆ U) :
    ∃ N : SpineNeighborhood P, N.region ⊆ U ∧ ¬ N.boundary.Homotopic (Path.refl N.base) := by
  obtain ⟨a, b, ha, hb, hai, hbi, he⟩ :=
    exists_embedded_commutator_periods P.first P.second P.center_mem.1 P.center_mem.2 P.traces_ne
  obtain ⟨N, hN, hw⟩ := hnarrow P a b U ha hb hai hbi hU hP
  exact ⟨N, hN, he N.base N.boundary hw⟩

theorem exists_disjoint_neighborhoods_of_upstream (P Q : CrossingPair X)
    (hnarrow : NarrowCommutatorNeighborhood X) (hd : Disjoint P.trace Q.trace) :
    ∃ (N : SpineNeighborhood P) (M : SpineNeighborhood Q),
      Disjoint N.region M.region ∧
        ¬ N.boundary.Homotopic (Path.refl N.base) ∧ ¬ M.boundary.Homotopic (Path.refl M.base) := by
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ :=
    normal_separation P.isCompact_trace.isClosed Q.isCompact_trace.isClosed hd
  obtain ⟨N, hN, heN⟩ := exists_essential_neighborhood_of_upstream P hnarrow hU hPU
  obtain ⟨M, hM, heM⟩ := exists_essential_neighborhood_of_upstream Q hnarrow hV hQV
  exact ⟨N, M, hUV.mono hN hM, heN, heM⟩

/-- The topological cut by the essential boundary of an embedded torus
has torus closures on both sides in the closed genus-two surface. -/
def EssentialTorusCut (X : GenusTwo) : Prop :=
  ∀ (P : CrossingPair X) (N : SpineNeighborhood P),
    (¬ N.boundary.Homotopic (Path.refl N.base)) →
      Nonempty (TorusSides (X := X) (range N.boundary))

/-- The closed exterior of disjoint torus neighborhoods, with the
two actual boundary traces assigned to the two ends. -/
def AnnularExterior (X : GenusTwo) : Prop :=
  ∀ (P Q : CrossingPair X) (N : SpineNeighborhood P) (M : SpineNeighborhood Q),
    Disjoint N.region M.region →
    let A := (interior N.region ∪ interior M.region)ᶜ
    ∃ (E : unitInterval × UnitAddCircle ≃ₜ A)
      (hN : range N.boundary ⊆ A) (hM : range M.boundary ⊆ A),
      (∀ t : unitInterval, (E.symm ⟨N.boundary t, hN (mem_range_self t)⟩).1 = 0) ∧
      (∀ t : unitInterval, (E.symm ⟨M.boundary t, hM (mem_range_self t)⟩).1 = 1)

/-- The ambient step in straightening an embedded essential boundary.
A trace-carrying homeomorphism suffices for the closure transport. -/
def AmbientBoundaryStraightening (X : GenusTwo) : Prop :=
  ∀ (x : X.val.carrier) (p : Path x x) (ξ : SimpleGeodesic X.val),
    InjOn p {t | (t : ℝ) < 1} → FreeHomotopic X.val p ξ.path →
    ∃ E : X.val.carrier ≃ₜ X.val.carrier, E '' range p = range ξ.path

end Bolza.HyperellipticQuotientG9SeparatorNeighborhood

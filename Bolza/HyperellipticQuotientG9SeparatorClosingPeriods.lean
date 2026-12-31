/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakTriple.SpokePairPeriods
import Bolza.PeakTriple.CommutatorBoundary

set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorClosingPeriods

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.ClosedGeodesicsLoops (projection_covering)
open PaperSkeleton.Straightening.Carriers (carrier)
open PaperSkeleton.BersDraft.Hyperelliptic PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc (BranchArc)
open PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart (BranchChart)
open HyperellipticQuotientG9SeparatorCrossingPair (CrossingPair)
open PeakTriple.SpokeDevelop (Edge)
open PeakTriple.SpokeNativePeriod (MarkedPeriod native_period_of_edge)
open PeakTriple.SpokePairPeriods (periods_of_marked_spokes)
open PeakTriple.CommutatorBoundary (projected_commutator_axis)
open PeakTriple.BoundaryWalk (walk)
open PeakMarkedChart.G5Periods (Periods)
open scoped UpperHalfPlane

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- The two branch charts with the same lifted centre give the same
turn. This lets the cuff readout and the radius use their existing
charts even when they were selected by different constructions. -/
theorem branch_turn_eq_at_centre {z : ℍ} (A B : BranchChart h z) : A.turn = B.turn := by
  have hπ : X.val.projection ∘ (A.turn : ℍ → ℍ) = X.val.projection ∘ (B.turn : ℍ → ℍ) :=
    funext fun w => (A.projects_turn w).trans (B.projects_turn w).symm
  have he := (projection_covering X.val).eq_of_comp_eq A.turn.continuous B.turn.continuous
    hπ z (A.center_fixed.trans B.center_fixed.symm)
  exact IsometryEquiv.ext (congrFun he)

/-- Read the actual based cuff periods at the common developed branch point. -/
theorem closing_periods_of_developed_spokes (P : CrossingPair X) {u v w : Space h}
    {a : BranchArc h u v} {b : BranchArc h u w} {o x y : ℍ}
    (F : Edge a o y) (G : Edge b o x)
    (ha : project h ⁻¹' range a.path = range P.first.path)
    (hb : project h ⁻¹' range b.path = range P.second.path)
    (O : BranchChart h o) (A : BranchChart h x) (B : BranchChart h y) :
    Nonempty (MarkedPeriod P.first O B × MarkedPeriod P.second O A) := by
  obtain ⟨⟨J⟩, _⟩ := native_period_of_edge F O B P.first ha
  obtain ⟨⟨K⟩, _⟩ := native_period_of_edge G O A P.second hb
  exact ⟨⟨J, K⟩⟩

/-- The peripheral marking keeps the same two oriented periods when
relating their commutator to the separating cuff. -/
theorem peripheral_axis_of_closing_periods (P : CrossingPair X) {o x y : ℍ}
    {O : BranchChart h o} {A : BranchChart h x} {B : BranchChart h y}
    (J : MarkedPeriod P.first O B) (K : MarkedPeriod P.second O A) (ξ : SimpleGeodesic X.val)
    (hword : FreeHomotopic X.val (walk J.loop K.loop J.loop.symm K.loop.symm) ξ.path ∨
      FreeHomotopic X.val (walk J.loop K.loop J.loop.symm K.loop.symm) ξ.path.symm) :
    ∃ E : Periods P, E.liftPoint = o ∧
      (E.a : ℍ ≃ᵢ ℍ) = B.turn * O.turn ∧ (E.b : ℍ ≃ᵢ ℍ) = A.turn * O.turn ∧
      X.val.projection '' carrier (E.a * E.b * E.a⁻¹ * E.b⁻¹) = range ξ.path := by
  let E := periods_of_marked_spokes P J K
  exact ⟨E, rfl, J.turns, K.turns, projected_commutator_axis J.loop K.loop
    J.based K.based ξ hword⟩

end Bolza.HyperellipticQuotientG9SeparatorClosingPeriods

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut
import Bolza.PaperSkeleton.ClosedGeodesicsLengths
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleSeparating

open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics

/-- The complement of the trace of a separating geodesic is disconnected. -/
def Separating {X : GenusTwo} (ξ : SimpleGeodesic X.val) : Prop :=
  ¬ IsPreconnected (Set.range ξ.path)ᶜ

end Bolza.PaperSkeleton.BersDraft.HighSystoleSeparating

namespace Bolza.TorusOneHoledCut

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.Theta
open PaperSkeleton.ClosedGeodesicsLengths (exists_min_length_simpleGeodesic)
open PaperSkeleton.BersDraft.HighSystoleSeparating
open PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut

/-- Nonemptiness of the two sides of an arbitrary separator. The witnesses have no
length bound and need not minimize.
-/
def SideInteriorNonempty : Prop :=
  ∀ (X : GenusTwo) (ξ : SimpleGeodesic X.val), Separating (X := X) ξ →
    ∃ α γ : SimpleGeodesic X.val,
      range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base ∧
      range γ.path ⊆ connectedComponentIn (range ξ.path)ᶜ γ.base ∧
      connectedComponentIn (range ξ.path)ᶜ γ.base ≠ connectedComponentIn (range ξ.path)ᶜ α.base

variable {X : GenusTwo}

private theorem component_eq_of_trace (ξ α : SimpleGeodesic X.val) {x : X.val.carrier}
    (h : range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ x) :
    connectedComponentIn (range ξ.path)ᶜ α.base = connectedComponentIn (range ξ.path)ᶜ x :=
  (connectedComponentIn_eq (h ⟨0, α.path.source⟩)).symm

/-- Realize the minimum over all simple geodesics in the given open side,
so its length can be compared with a crossing competitor on that side. -/
theorem exists_side_minimum (ξ : SimpleGeodesic X.val) (x : X.val.carrier)
    (h : ∃ α : SimpleGeodesic X.val, range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ x) :
    ∃ α : SimpleGeodesic X.val, range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ x ∧
      (∀ c : SimpleGeodesic X.val, range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base →
        α.length ≤ c.length) := by
  let S : Set (SimpleGeodesic X.val) :=
    {c | range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ x}
  obtain ⟨α, hα, hmin⟩ := exists_min_length_simpleGeodesic X.val S h
  refine ⟨α, hα, fun c hc => hmin c ?_⟩
  change range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ x
  rwa [← component_eq_of_trace ξ α hα]

/-- The ordered cut of the two opposite-side curves retains the actual
separator in slot zero and both interior curves in their original order. -/
theorem cut_with_side_curves (hCut : TraceCutStatement) (ξ α γ : SimpleGeodesic X.val)
    (hα : range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base)
    (hγ : range γ.path ⊆ connectedComponentIn (range ξ.path)ᶜ γ.base)
    (hopp : connectedComponentIn (range ξ.path)ᶜ γ.base ≠
      connectedComponentIn (range ξ.path)ᶜ α.base) :
    ∃ (l : Lengths) (P : PantsDecomposition X l),
      P.curves 0 = ξ ∧ P.curves 1 = α ∧ P.curves 2 = γ := by
  have da : Disjoint (range α.path) (range ξ.path) :=
    disjoint_left.mpr fun _ hp hξ => connectedComponentIn_subset _ _ (hα hp) hξ
  have dg : Disjoint (range γ.path) (range ξ.path) :=
    disjoint_left.mpr fun _ hp hξ => connectedComponentIn_subset _ _ (hγ hp) hξ
  have dag : Disjoint (range α.path) (range γ.path) := by
    refine disjoint_left.mpr fun _ hp hq => hopp ?_
    exact (connectedComponentIn_eq (hγ hq)).trans (connectedComponentIn_eq (hα hp)).symm
  let c : Fin 3 → SimpleGeodesic X.val := ![ξ, α, γ]
  have hpair : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact da | exact da.symm | exact dg | exact dg.symm |
        exact dag | exact dag.symm
  obtain ⟨P, hP⟩ := hCut X c hpair
  refine ⟨_, P, ?_, ?_, ?_⟩ <;> rw [hP] <;> rfl

/-- The shortest interior geodesics of the two distinct components. -/
theorem exists_opposite_minima_of_upstream (hside : SideInteriorNonempty)
    (ξ : SimpleGeodesic X.val) (hsep : Separating (X := X) ξ) :
    ∃ α γ : SimpleGeodesic X.val,
      range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base ∧
      range γ.path ⊆ connectedComponentIn (range ξ.path)ᶜ γ.base ∧
      connectedComponentIn (range ξ.path)ᶜ γ.base ≠ connectedComponentIn (range ξ.path)ᶜ α.base ∧
      (∀ c : SimpleGeodesic X.val, range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base →
        α.length ≤ c.length) ∧
      (∀ c : SimpleGeodesic X.val, range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ γ.base →
        γ.length ≤ c.length) := by
  obtain ⟨a, g, ha, hg, hne⟩ := hside X ξ hsep
  obtain ⟨α, hα, hamin⟩ := exists_side_minimum ξ a.base ⟨a, ha⟩
  obtain ⟨γ, hγ, hgmin⟩ := exists_side_minimum ξ g.base ⟨g, hg⟩
  have ea := component_eq_of_trace ξ α hα
  have eg := component_eq_of_trace ξ γ hγ
  refine ⟨α, γ, ?_, ?_, fun h => hne (eg.symm.trans (h.trans ea)), hamin, hgmin⟩
  · rwa [ea]
  · rwa [eg]

/-- A tightened competitor disjoint from the separator belongs to the
same side as the minimal cuff when it intersects that cuff. -/
theorem competitor_on_side (ξ α c : SimpleGeodesic X.val)
    (hα : range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base)
    (hd : Disjoint (range c.path) (range ξ.path))
    (hcross : (range α.path ∩ range c.path).ncard = 1) :
    range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcross
  have hpm : p ∈ range α.path ∩ range c.path := by rw [hp]; exact mem_singleton p
  have hs : range c.path ⊆ (range ξ.path)ᶜ :=
    fun _ hx hξ => disjoint_left.mp hd hx hξ
  have hconn : IsPreconnected (range c.path) :=
    isPreconnected_range c.path.continuous
  rw [connectedComponentIn_eq (hα hpm.1)]
  exact hconn.subset_connectedComponentIn hpm.2 hs

end Bolza.TorusOneHoledCut

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontiers
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideArea
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideHomeomorph

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBalancedCut

open Set GluedCurve MeasureTheory
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open Geodesics (BalancedCut)
open BranchMarks (quotientMap)
open SlitSideSets (uncutPreimage side sides_disjoint side_open sides_union)

private theorem lifted_trace_complement :
    uncutPreimage = (⋃ i, quotientMap ⁻¹' Matching.edge i)ᶜ := by
  let Q : Space → SphereMarking.Sphere := quotientMap
  change Q ⁻¹' (⋃ i, Matching.edge i)ᶜ = (⋃ i, Q ⁻¹' Matching.edge i)ᶜ
  rw [preimage_compl, preimage_iUnion]

private theorem trace_union {c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness)}
    (hc : (⋃ i, range (c i).path)ᶜ = uncutPreimage) :
    (⋃ i, range (c i).path) = ⋃ i, quotientMap ⁻¹' Matching.edge i :=
  compl_injective (hc.trans lifted_trace_complement)

private theorem bounds_of_sheets {c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness)}
    (hc : (⋃ i, range (c i).path)ᶜ = uncutPreimage)
    (E : SlitSideSets.Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) (b : Bool) :
    frontier (side E b) = ⋃ i, range (c i).path :=
  (SlitFrontiers.side_frontier E hE b).trans (trace_union hc).symm

/-- Form the cut with the supplied sheet function as its side field. -/
def ofSheets (c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness))
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)))
    (hc : (⋃ i, range (c i).path)ᶜ = uncutPreimage)
    (E : SlitSideSets.Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (harea : ∀ b, (Model.volume (surface bolzaWitness)).real (side E b) = 2 * Real.pi) :
    BalancedCut (surface bolzaWitness) :=
  { count := 3
    count_eq := Or.inr rfl
    curves := c
    disjoint := hd
    side := side E
    sides_disjoint := sides_disjoint E
    openSide := side_open E
    connectedSide := SlitSideHomeomorph.side_connected E
    complement := (sides_union E).trans hc.symm
    boundsEachSide := bounds_of_sheets hc E hE
    halfArea := harea }

/-- The three marked cuff traces cut the fixed Bolza surface into open
connected sides, each with the full cuff frontier and area `2 * π`. -/
theorem exists_balancedCut :
    ∃ D : BalancedCut (surface bolzaWitness), ∃ h : D.count = 3,
      ∀ i : Fin 3, (D.curves (i.cast h.symm)).length = BolzaFN.lengths.val i := by
  obtain ⟨c, hl, hd, hc⟩ := FixedCuffFamily.exists_reference_cuffs
  obtain ⟨E, hE, harea⟩ := SlitSideArea.exists_halfArea_sides
  exact ⟨ofSheets c hd hc E hE harea, rfl, hl⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBalancedCut

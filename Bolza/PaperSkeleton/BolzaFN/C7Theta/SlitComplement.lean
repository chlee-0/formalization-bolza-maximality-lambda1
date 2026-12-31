/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Matching
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitComplement

open Set
open BranchMarks (quotientMap label range_label)
open NativeEulerBranchCover (branchValues)
open Matching (edge edge_endpoints)

def uncut : Set SphereMarking.Sphere := (⋃ i, edge i)ᶜ

theorem branchValues_subset_slits : branchValues ⊆ ⋃ i, edge i := by
  rw [← range_label]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact mem_iUnion.mpr ⟨0, (edge_endpoints 0).1⟩
  · exact mem_iUnion.mpr ⟨0, (edge_endpoints 0).2⟩
  · exact mem_iUnion.mpr ⟨1, (edge_endpoints 1).1⟩
  · exact mem_iUnion.mpr ⟨1, (edge_endpoints 1).2⟩
  · exact mem_iUnion.mpr ⟨2, (edge_endpoints 2).1⟩
  · exact mem_iUnion.mpr ⟨2, (edge_endpoints 2).2⟩

theorem uncut_covering : IsCoveringMapOn quotientMap uncut := by
  intro x hx
  exact BranchMarks.marked_cover x (fun h => hx (branchValues_subset_slits h))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitComplement

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClosedIncidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClosedStrata

open Set Topology
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

/-- A contact certificate for unlabelled slots gives disjointness of
the distinct labelled open edges. -/
theorem distinct_edge_images_disjoint (G : Fin f → C(FaceDomain, Y))
    (hcontact : ∀ p q, (openSlot G p ∩ openSlot G q).Nonempty → openSlot G p = openSlot G q)
    {a b : Fin (Nat.card (EdgeLabel G))} (hab : a ≠ b) :
    Disjoint (edgeMap G a '' positiveWeights) (edgeMap G b '' positiveWeights) := by
  apply disjoint_left.mpr
  intro x ha hb
  apply hab
  apply (edgeNumber G).symm.injective
  apply Subtype.ext
  rw [← openSlot_edgeRepresentative G a, ← openSlot_edgeRepresentative G b]
  exact hcontact _ _ ⟨x, ha, hb⟩

end Bolza.TorusSideHandleClosedStrata

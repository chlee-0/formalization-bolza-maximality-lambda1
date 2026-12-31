/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshEuler
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
import Bolza.TorusTwoHoledCutFourHoled
import Bolza.TorusTwoHoledCutMeshDefect
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutMeshForest

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum TorusTwoHoledCutPieces TorusTwoHoledCutEuler
open TorusTwoHoledCutFourHoled TorusTwoHoledCutMeshCore TorusTwoHoledCutMeshEuler

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

/-- The sole piece of the double cut has four boundary cycles. In the
existing dual-tree deletion its remaining nonboundary edges form a forest.
This gives the mesh for the compact genus-zero comparison. -/
theorem four_bank_forest (D : Pieces c₀ α) (T : ∀ k, PieceMesh D k)
    (hEven : ∀ k, Even (eulerCount (T k).cw + (boundaryCount D.incident k : ℤ)))
    (h₀ : IsPreconnected (range c₀.path)ᶜ) (hα : IsPreconnected (range α.path)ᶜ)
    (hd : α ∈ alphaFamily c₀) :
    ∃ k : Fin D.count, boundaryCount D.incident k = 4 ∧
      ∃ removed : Finset (Fin (T k).e),
        DualTree (T k).mesh Finset.univ removed ∧
        (primal (T k).mesh.ends (forestEdges (T k).mesh removed)).IsAcyclic := by
  let E := eulerPieces D T hEven
  have hcount := count_eq_one E h₀ hα hd
  have hD : D.count = 1 := hcount
  let k : Fin D.count := ⟨0, by omega⟩
  obtain ⟨hg, hb⟩ := genus_zero_four_banks E hcount k
  have hf := E.eulerFormula k
  rw [hg, hb] at hf
  have hχ : eulerCount (T k).cw = -2 := by
    change eulerCount (T k).cw = _ at hf
    omega
  have hb' : boundaryCount D.incident k = 4 := hb
  rw [TorusTwoHoledCutMeshDefect.euler_eq_mesh_counts (T k)] at hχ
  have heq : ((T k).v : ℤ) - ((T k).e : ℤ) + ((T k).f : ℤ) +
      (boundaryCount D.incident k : ℤ) = 2 := by omega
  obtain ⟨removed, R⟩ := exists_dualTree (T k).mesh
  exact ⟨k, hb', removed, R, forest_acyclic R heq⟩

end Bolza.TorusTwoHoledCutMeshForest

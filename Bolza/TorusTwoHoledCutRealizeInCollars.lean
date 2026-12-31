/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCollars
public import Bolza.TorusTwoHoledCutIndexedMesh

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutRealizeInCollars

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars TorusTwoHoledCutIndexedMesh

/-- The remaining realization on the Fermi collars of the given cuffs.
The required CW cells, signed cycles, and native triangles refer to the
same compact piece and open component. -/
def RealizeInCollars (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : GenusTwo) (c : Fin n → SimpleGeodesic S.val)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path))),
    let A := (exists_collars c hd).some
    ∃ D : Core A, ∀ k, Nonempty (RealizedPiece D k)

theorem realizedCutData_of_upstream (n : ℕ) [NeZero n] (h : RealizeInCollars n) :
    RealizedCutData n := by
  intro S c hd
  obtain ⟨D, hD⟩ := h S c hd
  exact ⟨(exists_collars c hd).some, D, hD⟩

end Bolza.TorusTwoHoledCutRealizeInCollars

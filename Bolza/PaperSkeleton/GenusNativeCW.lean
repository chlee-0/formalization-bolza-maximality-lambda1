/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartCellCW

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.GenusNativeCW

open Model Topology ThinPartEmbeddedCollar

/-- The counted CW presentation of the actual quotient of a supplied surface. -/
def nativeCW (X : Surface) : CWComplex (Set.univ : Set (Ambient X.group)) := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  exact ThinPartCellCW.nativeCW X.group X.disjoint UpperHalfPlane.I

theorem nativeCW_finite (X : Surface) (n : ℕ) : Finite ((nativeCW X).cell n) := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  exact ThinPartCellCW.cellIndex_finite X.group X.disjoint UpperHalfPlane.I n

theorem nativeCW_empty (X : Surface) (n : ℕ) : IsEmpty ((nativeCW X).cell (n + 3)) :=
  inferInstanceAs (IsEmpty Empty)

theorem nativeCW_two (X : Surface) : Nat.card ((nativeCW X).cell 2) = 1 := by
  change Nat.card Unit = 1
  simp [Nat.card_eq_fintype_card]

end Bolza.PaperSkeleton.GenusNativeCW

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.GenusNativeCW
import Bolza.ThinPartVertexParity

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.GenusNativeCount

open Model GenusNativeCW ThinPartEmbeddedCollar

private theorem euler_count_of_odd (V E : ℕ) (hOdd : Odd (V + E)) (hLe : V + 3 ≤ E) :
    (V : ℤ) - E + 1 = 2 - 2 * (((E - V + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- The oriented native cell count determines a natural genus. -/
theorem exists_nativeCW_euler_genus (X : Surface) :
    ∃ g : ℕ, (Nat.card ((nativeCW X).cell 0) : ℤ) -
      Nat.card ((nativeCW X).cell 1) + Nat.card ((nativeCW X).cell 2) = 2 - 2 * (g : ℤ) := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  let V := Nat.card (ThinPartJunctionStars.quotientJunctions X.group UpperHalfPlane.I)
  let E := Nat.card (ThinPartCellGluing.edges X.group UpperHalfPlane.I)
  refine ⟨(E - V + 1) / 2, ?_⟩
  rw [nativeCW_two]
  exact euler_count_of_odd V E
    (ThinPartVertexParity.edges_vertices_odd X.group X.disjoint X.orientation UpperHalfPlane.I)
    (ThinPartVertexParity.edges_ge_vertices_add_three
      X.group X.disjoint X.orientation UpperHalfPlane.I)

end Bolza.PaperSkeleton.GenusNativeCount

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.GenusNativeCW
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.TopologicalGenus

open Model ThinPartEmbeddedCollar Topology Set TauCeti
open scoped UpperHalfPlane

/-- The actual carrier has the finite CW type of the supplied quotient. -/
theorem finiteCWType (X : Surface) : TauCeti.FiniteCWType X.carrier := by
  let A := Ambient X.group
  letI : T2Space A := X.quotient.isEmbedding.t2Space
  letI : CompactSpace A := X.quotient.symm.compactSpace
  letI := GenusNativeCW.nativeCW X
  letI : RelCWComplex.Finite (Set.univ : Set A) :=
    ThinPartCellCW.nativeCW_finite X.group X.disjoint UpperHalfPlane.I
  letI := TauCeti.FiniteCWType.of_cwComplex (Set.univ : Set A)
  exact (X.quotient.symm.trans (Homeomorph.Set.univ A).symm).toHomotopyEquiv.finiteCWType

/-- Read the supplied genus on the native CW model of the deck quotient. -/
private theorem source_eulerChar_of_genus (X : Surface) (g : ℕ) (hg : HasGenus X g)
    {Y : Type} [TopologicalSpace Y] [FiniteCWType Y] (e : Y ≃ₜ X.carrier) :
    eulerChar Y = 2 - 2 * (g : ℤ) := by
  let A := Ambient X.group
  letI : T2Space A := X.quotient.isEmbedding.t2Space
  letI : CompactSpace A := X.quotient.symm.compactSpace
  letI K := ThinPartCellCW.nativeCW X.group X.disjoint UpperHalfPlane.I
  have hfin (n : ℕ) : Finite (K.cell n) :=
    ThinPartCellCW.cellIndex_finite X.group X.disjoint UpperHalfPlane.I n
  have hempty (n : ℕ) : IsEmpty (K.cell (n + 3)) := inferInstanceAs (IsEmpty Empty)
  letI : RelCWComplex.Finite (univ : Set A) :=
    ThinPartCellCW.nativeCW_finite X.group X.disjoint UpperHalfPlane.I
  let eu : Y ≃ₜ (univ : Set A) := (e.trans X.quotient.symm).trans (Homeomorph.Set.univ A).symm
  rw [eulerChar_eq_cwEulerChar eu.toHomotopyEquiv,
    cwEulerChar_eq_sum_range (univ : Set A) (N := 3) (by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact hempty k)]
  change (Finset.range 3).sum (fun n => (-1 : ℤ) ^ n * (Nat.card (K.cell n) : ℤ)) = _
  calc
    _ = (Nat.card (K.cell 0) : ℤ) - Nat.card (K.cell 1) + Nat.card (K.cell 2) := by
      norm_num [Finset.sum_range_succ, sub_eq_add_neg]
    _ = _ := hg A X.quotient K hfin hempty

/-- Tau Ceti reads the same genus as the supplied hyperbolic surface. -/
theorem genus_eq (X : Surface) (g : ℕ) (hg : HasGenus X g) :
    letI := finiteCWType X
    TauCeti.RiemannSurface.genus X.carrier = g := by
  letI := finiteCWType X
  exact TauCeti.RiemannSurface.genus_eq_of_eulerChar_eq
    (source_eulerChar_of_genus X g hg (Homeomorph.refl X.carrier))

#print axioms source_eulerChar_of_genus
#print axioms finiteCWType
#print axioms genus_eq

end Bolza.PaperSkeleton.YangYau.TopologicalGenus

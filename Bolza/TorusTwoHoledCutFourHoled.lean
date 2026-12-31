/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutEuler
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutFourHoled

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum TorusTwoHoledCutPieces TorusTwoHoledCutEuler
open scoped BigOperators

/-- The compact genus-zero, four-boundary classification case, on a
collar-trimmed Euler piece with its four signed boundary circles.
-/
def FourBoundaryInteriorClassification : Prop :=
  ∀ {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
    (D : EulerPieces c₀ α) (k : Fin D.count),
    D.genus k = 0 → boundaryCount D.incident k = 4 →
    Nonempty (↥(interior (D.piece k)) ≃ₜ ↥(interior fourHoledRegion))

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

private theorem sum_eq_of_count_one {n : ℕ} (h : n = 1) {M : Type}
    [AddCommMonoid M] (f : Fin n → M) (k : Fin n) :
    (∑ j, f j) = f k := by
  subst n
  have hk : k = 0 := Subsingleton.elim _ _
  rw [Fin.sum_univ_one, hk]

theorem genus_zero_four_banks (D : EulerPieces c₀ α) (h : D.count = 1) (k : Fin D.count) :
    D.genus k = 0 ∧ boundaryCount D.incident k = 4 := by
  have hχ := D.eulerSum
  have hb := boundaryCount_sum D.incident
  rw [sum_eq_of_count_one h (fun j => eulerCount (D.cw j)) k] at hχ
  rw [sum_eq_of_count_one h (boundaryCount D.incident) k] at hb
  have hf := D.eulerFormula k
  exact ⟨by omega, hb⟩

theorem doubleCutFourHoled_of_upstream (hPieces : TwoCutEulerData)
    (hClassify : FourBoundaryInteriorClassification) : DoubleCutFourHoled := by
  intro S c₀ α h₀ hα hd
  obtain ⟨D⟩ := hPieces S c₀ α hd
  have h := count_eq_one D h₀ hα hd
  let k : Fin D.count := ⟨0, by omega⟩
  obtain ⟨hg, hb⟩ := genus_zero_four_banks D h k
  obtain ⟨e⟩ := hClassify D k hg hb
  rw [← side_eq_complement D h k]
  exact ⟨(D.compress k).trans e⟩

end Bolza.TorusTwoHoledCutFourHoled

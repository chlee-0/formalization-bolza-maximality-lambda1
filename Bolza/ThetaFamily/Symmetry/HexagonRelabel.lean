/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.HexagonFaces
public import Bolza.HyperbolicPolygons.Uniqueness
import Mathlib.Tactic.Abel

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.HexagonRelabel

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Coordinates (form_comm)
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Uniqueness (rotate)
open HyperbolicPants.Gluing (cuffIndex seamIndex)
open HyperbolicPants.HexagonFaces (mem_side_iff)

/-- Read cuff labels cyclically, or in the opposite cyclic order. -/
def cuffLabel (a : Fin 3) (backwards : Bool) (i : Fin 3) : Fin 3 :=
  if backwards then a - i else a + i

private theorem perm_values (a b c : Fin 3) :
    a ≠ b → b ≠ c → a ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a - 1 ∧ c = a - 2) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

/-- Every permutation of the three cuffs is a cyclic or a reversed cyclic order. -/
theorem exists_cuffLabel (σ : Equiv.Perm (Fin 3)) :
    ∃ (a : Fin 3) (backwards : Bool), ∀ i, cuffLabel a backwards i = σ i := by
  have hab : σ 0 ≠ σ 1 := fun h => (by decide +kernel : (0 : Fin 3) ≠ 1) (σ.injective h)
  have hbc : σ 1 ≠ σ 2 := fun h => (by decide +kernel : (1 : Fin 3) ≠ 2) (σ.injective h)
  have hac : σ 0 ≠ σ 2 := fun h => (by decide +kernel : (0 : Fin 3) ≠ 2) (σ.injective h)
  rcases perm_values (σ 0) (σ 1) (σ 2) hab hbc hac with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨σ 0, false, fun i => ?_⟩
    fin_cases i
    · simp [cuffLabel]
    · exact h₁.symm
    · exact h₂.symm
  · refine ⟨σ 0, true, fun i => ?_⟩
    fin_cases i
    · simp [cuffLabel]
    · exact h₁.symm
    · exact h₂.symm

def sideIndex (a : Fin 3) (backwards : Bool) (i : Fin 6) : Fin 6 :=
  if backwards then cuffIndex a - i else cuffIndex a + i

/-- A reversed side starts at the old terminal vertex. -/
def vertexIndex (a : Fin 3) (backwards : Bool) (i : Fin 6) : Fin 6 :=
  if backwards then cuffIndex a + 1 - i else cuffIndex a + i

theorem sideIndex_cuff (a : Fin 3) (backwards : Bool) (i : Fin 3) :
    sideIndex a backwards (cuffIndex i) = cuffIndex (cuffLabel a backwards i) := by
  cases backwards <;> fin_cases a <;> fin_cases i <;> decide +kernel

theorem sideIndex_seam (a : Fin 3) (backwards : Bool) (i : Fin 3) :
    sideIndex a backwards (seamIndex i) =
      seamIndex (if backwards then a - i - 1 else a + i) := by
  cases backwards <;> fin_cases a <;> fin_cases i <;> decide +kernel

private theorem rev_start (k i : Fin 6) : k + 1 - i = (k - i) + 1 := by abel

private theorem rev_end (k i : Fin 6) : k + 1 - (i + 1) = k - i := by abel

private theorem rev_next (k i : Fin 6) : (k - (i + 1)) + 1 = k - i := by abel

/-- Reverse the cyclic vertex order, starting at the old end of side `k`. -/
def reverseAt (H : RightAngledHexagon) (k : Fin 6) : RightAngledHexagon where
  vertex i := H.vertex (k + 1 - i)
  line i := H.line (k - i)
  start_mem i := by rw [rev_start]; exact H.end_mem (k - i)
  end_mem i := by rw [rev_end]; exact H.start_mem (k - i)
  right_angle i := by
    have h := H.right_angle (k - (i + 1))
    rw [rev_next] at h
    exact (form_comm _ _).trans h
  strict_side i j hj hj' := by
    have hinj : Function.Injective (fun m : Fin 6 => k + 1 - m) := by
      intro p q hpq
      change k + 1 - p = k + 1 - q at hpq
      calc
        p = k + 1 - (k + 1 - p) := by abel
        _ = k + 1 - (k + 1 - q) := congrArg (fun r => k + 1 - r) hpq
        _ = q := by abel
    apply H.strict_side (k - i) (k + 1 - j)
    · exact fun he => hj' (hinj (he.trans (rev_end k i).symm))
    · exact fun he => hj (hinj (he.trans (rev_start k i).symm))

/-- Relabelling leaves the geometric hexagon unchanged. -/
def relabel (H : RightAngledHexagon) (a : Fin 3) (backwards : Bool) : RightAngledHexagon :=
  if backwards then reverseAt H (cuffIndex a) else rotate H (cuffIndex a)

theorem relabel_vertex (H : RightAngledHexagon) (a : Fin 3) (backwards : Bool) (i : Fin 6) :
    (relabel H a backwards).vertex i = H.vertex (vertexIndex a backwards i) := by
  cases backwards <;> rfl

private theorem relabel_line (H : RightAngledHexagon) (a : Fin 3) (backwards : Bool) (i : Fin 6) :
    (relabel H a backwards).line i = H.line (sideIndex a backwards i) := by
  cases backwards <;> rfl

theorem relabel_length (H : RightAngledHexagon) (a : Fin 3) (backwards : Bool) (i : Fin 6) :
    (relabel H a backwards).length i = H.length (sideIndex a backwards i) := by
  cases backwards
  · exact HyperbolicPolygons.Uniqueness.rotate_length H (cuffIndex a) i
  · change dist (H.vertex (cuffIndex a + 1 - i))
        (H.vertex (cuffIndex a + 1 - (i + 1))) =
      dist (H.vertex (cuffIndex a - i)) (H.vertex ((cuffIndex a - i) + 1))
    rw [rev_start, rev_end]
    exact dist_comm _ _

private theorem sideIndex_surjective (a : Fin 3) (backwards : Bool) :
    Function.Surjective (sideIndex a backwards) := by
  intro i
  cases backwards
  · refine ⟨i - cuffIndex a, ?_⟩
    change cuffIndex a + (i - cuffIndex a) = i
    abel
  · refine ⟨cuffIndex a - i, ?_⟩
    change cuffIndex a - (cuffIndex a - i) = i
    abel

theorem mem_relabel_region (H : RightAngledHexagon) (a : Fin 3) (backwards : Bool) (z : ℍ) :
    z ∈ region (relabel H a backwards) ↔ z ∈ region H := by
  simp only [region, mem_iInter, relabel_line]
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := sideIndex_surjective a backwards i
    exact h j
  · exact fun h i => h (sideIndex a backwards i)

theorem mem_relabel_side (H : RightAngledHexagon) (a : Fin 3) (backwards : Bool)
    (i : Fin 6) (z : ℍ) :
    z ∈ (relabel H a backwards).side i ↔ z ∈ H.side (sideIndex a backwards i) := by
  rw [mem_side_iff (relabel H a backwards) i z, mem_side_iff H (sideIndex a backwards i) z,
    mem_relabel_region, relabel_line]

end Bolza.ThetaFamily.Symmetry.HexagonRelabel

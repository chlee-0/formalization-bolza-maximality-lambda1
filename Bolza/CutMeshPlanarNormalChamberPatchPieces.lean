/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalActualFrontierSubdivision
import Bolza.CutMeshPlanarNormalChamberNormal
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberPatchPieces

open Set Metric
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberNormal
open CutMeshPlanarNormalChamberFrontier CutMeshPlanarNormalChamberEnds
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalActualFrontierSubdivision

variable {ι : Type*} {p q : ι → ℂ} {r : ι → ℝ}
variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (s : ι → Bool)

/-- The pieces available on a chamber frontier are its circular rim
and the two halves of each transverse end on its side of the band. -/
def frontierPiece : Option (ι × Bool) → Set ℂ
  | none => sphere 0 1
  | some (i, b) => halfBand (F i) b ∩ bandEnd (p i) (q i) (r i) (s i)

theorem frontierPiece_closed (k : Option (ι × Bool)) :
    IsClosed (frontierPiece F s k) := by
  rcases k with _ | ⟨i, b⟩
  · exact isClosed_sphere
  · exact (halfBand_compact (F i) b).isClosed.inter
      (isClosed_closedBall.inter (isClosed_eq (continuous_signedSide _ _ _) continuous_const))

theorem frontierPiece_cover [Finite ι] (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (hs : (strictChamber p q r s).Nonempty) :
    frontier (closure (strictChamber p q r s)) ⊆ ⋃ k, frontierPiece F s k := by
  rw [closure_strictChamber_eq_weak p q r s hs, frontier_weakChamber p q r s hpq]
  rintro z ⟨hz, hrim | hend⟩
  · exact mem_iUnion.mpr ⟨none, hrim⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hend
    have he : z ∈ bandEnd (p i) (q i) (r i) (s i) := ⟨hz.1, hi⟩
    have hb : z ∈ closedBand (p i) (q i) (r i) :=
      bandEnd_subset_band (p i) (q i) (hr i) (s i) he
    rw [← (halfBand_cover_and_seam (F i)).1] at hb
    exact hb.elim (fun h => mem_iUnion.mpr ⟨some (i, false), h, he⟩)
      (fun h => mem_iUnion.mpr ⟨some (i, true), h, he⟩)

private theorem half_sub_band (i : ι) (b : Bool) :
    halfBand (F i) b ⊆ closedBand (p i) (q i) (r i) := by
  intro z h
  rw [← (halfBand_cover_and_seam (F i)).1]
  cases b
  · exact Or.inl h
  · exact Or.inr h

/-- All pairwise intersections of the frontier pieces occur at an
endpoint or at the middle seam of a transverse band end. -/
theorem frontierPiece_inter_marks
    (hr : ∀ i, 0 < r i)
    (hF : ∀ i t u, CutMeshPlanarNormalChordLine.chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    {k l : Option (ι × Bool)} (hkl : k ≠ l) :
    frontierPiece F s k ∩ frontierPiece F s l ⊆
      range (fun z : ι × Bool × Fin 3 =>
        (F z.1 (extremeLevel (hr z.1) z.2.1, transverseMarks z.2.2)).val) := by
  have hR (i : ι) (b : Bool) {x : ℂ} (hrim : x ∈ sphere (0 : ℂ) 1)
      (he : x ∈ frontierPiece F s (some (i, b))) :
      x ∈ range (fun z : ι × Bool × Fin 3 =>
        (F z.1 (extremeLevel (hr z.1) z.2.1, transverseMarks z.2.2)).val) := by
    change x ∈ halfBand (F i) b ∩ bandEnd (p i) (q i) (r i) (s i) at he
    rw [halfBand_inter_end (hr i) (F i) (fun t u => (hF i t u).1)] at he
    obtain ⟨u, _, rfl⟩ := he
    rcases (hF i _ u).2.mp hrim with rfl | rfl
    · exact ⟨(i, s i, 0), rfl⟩
    · exact ⟨(i, s i, 2), rfl⟩
  intro x hx
  rcases k with _ | ⟨i, b⟩ <;> rcases l with _ | ⟨j, c⟩
  · exact (hkl rfl).elim
  · exact hR j c hx.1 hx.2
  · exact hR i b hx.2 hx.1
  · by_cases hij : i = j
    · subst j
      have hbc : b ≠ c := fun h => hkl (congrArg (fun u => some (i, u)) h)
      have hmid : x ∈ halfBand (F i) false ∩ halfBand (F i) true := by
        cases b <;> cases c
        · exact (hbc rfl).elim
        · exact ⟨hx.1.1, hx.2.1⟩
        · exact ⟨hx.2.1, hx.1.1⟩
        · exact (hbc rfl).elim
      rw [(halfBand_cover_and_seam (F i)).2] at hmid
      have h := hx.1
      change x ∈ halfBand (F i) b ∩ bandEnd (p i) (q i) (r i) (s i) at h
      rw [halfBand_inter_end (hr i) (F i) (fun t u => (hF i t u).1)] at h
      obtain ⟨t, ht⟩ := hmid
      obtain ⟨u, _, hu⟩ := h
      have he := (F i).injective (Subtype.ext (ht.trans hu.symm))
      have htu : t = extremeLevel (hr i) (s i) := congrArg Prod.fst he
      exact ⟨(i, s i, 1), (congrArg (fun a => (F i (a, bandMiddle)).val) htu.symm).trans ht⟩
    · exact (Set.disjoint_left.mp (hd hij)
        (half_sub_band F i b hx.1.1) (half_sub_band F j c hx.2.1)).elim

end Bolza.CutMeshPlanarNormalChamberPatchPieces

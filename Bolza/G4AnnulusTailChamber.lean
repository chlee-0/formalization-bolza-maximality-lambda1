/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandHalfPatches
public import Bolza.CutMeshPlanarNormalChamberCappedRange
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusTailChamber

open Set Metric
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberCappedRange
open CutMeshPlanarNormalChamberEnds CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

/-- Each transverse middle endpoint lies on the frontier of the
chamber reached by its band end. The chamber is the same for the
two copies of that endpoint in the band attachment. -/
theorem exists_chamber_at_middle_end
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i) (i : ι) (side : Bool) :
    ∃ s : ι → Bool, s i = side ∧ (strictChamber p q r s).Nonempty ∧
      (F i (extremeLevel (hr i) side, bandMiddle)).val ∈
        frontier (closure (strictChamber p q r s)) := by
  let t := extremeLevel (hr i) side
  let z := (F i (t, bandMiddle)).val
  have hb : z ∈ closedBand (p i) (q i) (r i) := (F i (t, bandMiddle)).property
  have hs : z ∉ sphere (0 : ℂ) 1 := by
    intro h
    rcases (hF i t bandMiddle).2.mp h with h | h
    · have he := congrArg (fun u : unitInterval => u.val) h
      change (1 / 2 : ℝ) = 0 at he
      norm_num at he
    · have he := congrArg (fun u : unitInterval => u.val) h
      change (1 / 2 : ℝ) = 1 at he
      norm_num at he
  have hz : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
    (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hb.1) (fun h => hs (mem_sphere_zero_iff_norm.mpr h)))
  have hlevel : signedSide (p i) (q i) side z = r i := by
    have ht := (hF i t bandMiddle).1
    change chordSide (p i) (q i) z = t.val at ht
    cases side <;> simp [signedSide, ht, t, extremeLevel]
  obtain ⟨s, ⟨hsi, hne, hcontact⟩, _⟩ :=
    exists_unique_chamber_at_bandEnd p q r hr hd i (hpq i) side hz hlevel
  have hcl : z ∈ closure (strictChamber p q r s) := by
    have hm : z ∈ closure (strictChamber p q r s) ∩ closedBand (p i) (q i) (r i) := by
      rw [hcontact]
      exact ⟨hb.1, hlevel⟩
    exact hm.1
  exact ⟨s, hsi, hne, subset_closure hcl, fun hi =>
    (chamber_interior_subset_unbanded hpq s hi).2 (mem_iUnion.mpr ⟨i, hb⟩)⟩

end Bolza.G4AnnulusTailChamber

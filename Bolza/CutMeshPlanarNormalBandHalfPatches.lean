/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandSideLabels
public import Bolza.CutMeshPlanarNormalChamberEnds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandHalfPatches

open Set Metric
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalChamberEnds

/-- The common transverse parameter of the two closed band patches. -/
def bandMiddle : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- A band patch reaches from one outside rim side up to the middle seam. -/
def halfBand {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) (right : Bool) : Set ℂ :=
  (fun z => (F z).val) '' {z | if right then bandMiddle ≤ z.2 else z.2 ≤ bandMiddle}

theorem halfBand_compact {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) (right : Bool) :
    IsCompact (halfBand F right) := by
  have hc : Continuous (fun z => (F z).val) := continuous_subtypeVal.comp F.continuous
  have hmid : Continuous (fun _ : LevelInterval r × unitInterval => bandMiddle) := continuous_const
  have hsnd : Continuous (Prod.snd : LevelInterval r × unitInterval → unitInterval) := continuous_snd
  cases right
  · exact (isClosed_le hsnd hmid).isCompact.image hc
  · exact (isClosed_le hmid hsnd).isCompact.image hc

/-- The two closed half-bands cover the band, and their full overlap is
the seam with the original common level parameter. -/
theorem halfBand_cover_and_seam {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) :
    halfBand F false ∪ halfBand F true = closedBand p q r ∧
    halfBand F false ∩ halfBand F true = range (fun t => (F (t, bandMiddle)).val) := by
  constructor
  · apply le_antisymm
    · rintro _ (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩) <;> exact (F z).property
    · intro z hz
      let v := F.symm ⟨z, hz⟩
      have hv := congrArg Subtype.val (F.apply_symm_apply ⟨z, hz⟩)
      rcases le_total v.2 bandMiddle with h | h
      · exact Or.inl ⟨v, h, hv⟩
      · exact Or.inr ⟨v, h, hv⟩
  · ext z
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, ⟨w, hw, he⟩⟩
      have he' : w = v := F.injective (Subtype.ext he)
      subst w
      have hv' : v.2 ≤ bandMiddle := hv
      have hw' : bandMiddle ≤ v.2 := hw
      have hu : v.2 = bandMiddle := le_antisymm hv' hw'
      exact ⟨v.1, congrArg (fun a => (F a).val) (Prod.ext rfl hu.symm)⟩
    · rintro ⟨t, rfl⟩
      have h : bandMiddle ≤ bandMiddle := le_rfl
      exact ⟨⟨(t, bandMiddle), h, rfl⟩, ⟨(t, bandMiddle), h, rfl⟩⟩

/-- A half-band meets the round rim exactly in its own outside side. -/
theorem halfBand_rim_trace {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r))
    (hF : ∀ t u, (F (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (right : Bool) :
    halfBand F right ∩ sphere (0 : ℂ) 1 =
      range (fun t => (F (t, if right then 1 else 0)).val) := by
  have hlo : (0 : unitInterval) < bandMiddle := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hhi : bandMiddle < (1 : unitInterval) := by
    change (1 / 2 : ℝ) < 1
    norm_num
  ext z
  constructor
  · rintro ⟨⟨⟨t, u⟩, hu, rfl⟩, hz⟩
    rcases (hF t u).mp hz with rfl | rfl
    · cases right
      · exact ⟨t, rfl⟩
      · exact (not_le_of_gt hlo hu).elim
    · cases right
      · exact (not_le_of_gt hhi hu).elim
      · exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    cases right
    · exact ⟨⟨(t, 0), hlo.le, rfl⟩, (hF t 0).mpr (Or.inl rfl)⟩
    · exact ⟨⟨(t, 1), hhi.le, rfl⟩, (hF t 1).mpr (Or.inr rfl)⟩

/-- Parameters of the two extreme levels, with the sign used by band ends. -/
def extremeLevel {r : ℝ} (hr : 0 < r) (s : Bool) : LevelInterval r :=
  if s then ⟨r, by constructor <;> linarith⟩ else ⟨-r, by constructor <;> linarith⟩

theorem halfBand_inter_end {p q : ℂ} {r : ℝ} (hr : 0 < r)
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r))
    (hF : ∀ t u, chordSide p q (F (t, u)).val = t.val) (s right : Bool) :
    halfBand F right ∩ bandEnd p q r s =
      (fun u => (F (extremeLevel hr s, u)).val) ''
        {u | if right then bandMiddle ≤ u else u ≤ bandMiddle} := by
  have hlevel (t : LevelInterval r) (u : unitInterval) :
      (F (t, u)).val ∈ bandEnd p q r s ↔ t = extremeLevel hr s := by
    have hball := (F (t, u)).property.1
    constructor
    · intro h
      have he : signedSide p q s (F (t, u)).val = r := h.2
      apply Subtype.ext
      cases s
      · change -chordSide p q (F (t, u)).val = r at he
        rw [hF] at he
        change t.val = -r
        linarith
      · change chordSide p q (F (t, u)).val = r at he
        rwa [hF] at he
    · rintro rfl
      refine ⟨hball, ?_⟩
      cases s
      · change -chordSide p q (F (extremeLevel hr false, u)).val = r
        rw [hF]
        exact neg_neg r
      · change chordSide p q (F (extremeLevel hr true, u)).val = r
        exact hF _ _
  ext z
  constructor
  · rintro ⟨⟨⟨t, u⟩, hu, rfl⟩, he⟩
    obtain rfl := (hlevel t u).mp he
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨(extremeLevel hr s, u), hu, rfl⟩, (hlevel _ u).mpr rfl⟩

end Bolza.CutMeshPlanarNormalBandHalfPatches

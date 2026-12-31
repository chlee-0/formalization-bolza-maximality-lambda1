/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankClosure
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapReadout
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapBandCompression
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCompression

open Set Topology
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitSideSets (Trivialization uncutPreimage)
open SlitSphericalCaps (height)
open SlitBankClosure (capSide exists_closedBankChart outerLevel innerLevel trimmedCap)
open SlitCapPolar (outerBank outerBankChart)
open SlitCapBandCompression (UnitDirection inner outer capBandCompression capBandCompression_outer)
open SlitRadialBand (band)

private theorem outer_pos : 0 < outerLevel := by norm_num

private theorem outer_lt_one : outerLevel < 1 := by norm_num

private theorem inner_pos : 0 < innerLevel := by norm_num

private theorem inner_lt_one : innerLevel < 1 := by norm_num

private abbrev R := band (fun _ : UnitDirection => 0) outer

private abbrev S := band inner outer

private def radialChart : outerBank outerLevel ≃ₜ R :=
  outerBankChart outer_pos outer_lt_one

private def annularBand : Set R := {p | inner p.val.1 ≤ p.val.2}

private def bandSubtype : S ≃ₜ annularBand where
  toFun p := ⟨⟨p.val, (SlitStrictBank.bound_pos inner_pos inner_lt_one p.val.1).le.trans
    p.property.1, p.property.2⟩, p.property.1⟩
  invFun p := ⟨p.val.val, p.property, p.val.property.2⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private theorem bandSubtype_outer (p : R) (hp : p.val.2 = outer p.val.1) :
    (bandSubtype (capBandCompression p)).val = p :=
  Subtype.ext (capBandCompression_outer p hp)

private theorem chart_in_trimmed {E : Trivialization} {b : Bool} {i : Fin 3} {k : Bool}
    (H : outerBank outerLevel ≃ₜ capSide E b outerLevel i)
    (hH : ∀ w, (H w).val = SlitBankInversion.bankMap le_rfl outer_lt_one i k w)
    (p : R) :
    (H (radialChart.symm p)).val ∈ trimmedCap E b i ↔ p ∈ annularBand := by
  have h := SlitCapReadout.height_le_iff (D := outerLevel) (d := innerLevel)
    le_rfl outer_lt_one inner_pos inner_lt_one i k (radialChart.symm p)
  change height i (quotientMap (SlitBankInversion.bankMap le_rfl outer_lt_one i k
      (radialChart.symm p))) ≤ innerLevel ↔
    inner (radialChart (radialChart.symm p)).val.1 ≤ (radialChart (radialChart.symm p)).val.2 at h
  rw [radialChart.apply_symm_apply] at h
  change ((H (radialChart.symm p)).val ∈ capSide E b outerLevel i ∧ _) ↔ _
  have he := congrArg (fun x : Space => height i (quotientMap x) ≤ innerLevel)
    (hH (radialChart.symm p))
  exact ⟨fun hp => h.mp (he.mp hp.2), fun hp => ⟨(H _).property, he.mpr (h.mpr hp)⟩⟩

private def annularToCap {E : Trivialization} {b : Bool} {i : Fin 3} {k : Bool}
    (H : outerBank outerLevel ≃ₜ capSide E b outerLevel i)
    (hH : ∀ w, (H w).val = SlitBankInversion.bankMap le_rfl outer_lt_one i k w) :
    annularBand ≃ₜ trimmedCap E b i := by
  let f (p : R) : Space := (H (radialChart.symm p)).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (H.isEmbedding.comp radialChart.symm.isEmbedding)
  have hpre : f ⁻¹' trimmedCap E b i = annularBand := Set.ext (chart_in_trimmed H hH)
  have hsub : trimmedCap E b i ⊆ range f := by
    intro x hx
    let q : capSide E b outerLevel i := ⟨x, hx.1⟩
    refine ⟨radialChart (H.symm q), ?_⟩
    change (H (radialChart.symm (radialChart (H.symm q)))).val = x
    rw [radialChart.symm_apply_apply, H.apply_symm_apply]
  exact (Homeomorph.setCongr hpre.symm).trans (hf.homeomorphOfSubsetRange hsub)

private theorem mem_outer_of_height {E : Trivialization} {b : Bool} {i : Fin 3} {k : Bool}
    (H : outerBank outerLevel ≃ₜ capSide E b outerLevel i)
    (hH : ∀ w, (H w).val = SlitBankInversion.bankMap le_rfl outer_lt_one i k w)
    (w : outerBank outerLevel) (hw : height i (quotientMap (H w).val) ≤ outerLevel) :
    (radialChart w).val.2 = outer (radialChart w).val.1 := by
  have he := congrArg (fun x : Space => height i (quotientMap x) ≤ outerLevel) (hH w)
  have h := SlitCapReadout.height_le_iff (D := outerLevel) (d := outerLevel)
    le_rfl outer_lt_one outer_pos outer_lt_one i k w
  change _ ↔ outer (radialChart w).val.1 ≤ (radialChart w).val.2 at h
  have hle : (radialChart w).val.2 ≤ outer (radialChart w).val.1 := (radialChart w).property.2
  exact le_antisymm hle (h.mp (he.mp hw))

/-- Compress the selected bank over a cap to the annular strip. The map
fixes every point of the outer cap circle. -/
theorem exists_capCompression (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) (b : Bool) (i : Fin 3) :
    ∃ H : capSide E b outerLevel i ≃ₜ trimmedCap E b i,
      ∀ x, height i (quotientMap x.val) ≤ outerLevel → (H x).val = x.val := by
  obtain ⟨k, H, hH⟩ := exists_closedBankChart le_rfl outer_lt_one E hE b i
  let T : annularBand ≃ₜ trimmedCap E b i := annularToCap H hH
  refine ⟨(H.symm.trans radialChart).trans (capBandCompression.trans (bandSubtype.trans T)), ?_⟩
  intro x hx
  let w := H.symm x
  let p := radialChart w
  have he : H w = x := H.apply_symm_apply x
  have hp : p.val.2 = outer p.val.1 :=
    mem_outer_of_height H hH w (by rwa [he])
  change (H (radialChart.symm (bandSubtype (capBandCompression p)).val)).val = x.val
  rw [bandSubtype_outer p hp, radialChart.symm_apply_apply, he]

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCompression

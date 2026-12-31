/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideHomeomorph
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapComplement

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideTruncation

open Set Topology
open GluedCurve (Space)
open SphereMarking (Sphere)
open BranchMarks (quotientMap)
open SlitSideSets (uncutPreimage Trivialization side)
open SlitSideHomeomorph (sideHomeomorph sideHomeomorph_val)
open SlitCapComplement (capComplement capComplement_subset_uncut capComplement_pants)

def truncatedSide (E : Trivialization) (b : Bool) (d : ℝ) : Set Space :=
  side E b ∩ quotientMap ⁻¹' capComplement d

/-- Over the complement of the cap interiors, a single open sheet is
homeomorphic to the base compact cut model. -/
theorem truncatedSide_homeomorphic (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) {d : ℝ} (hd : d < 1) :
    Nonempty (truncatedSide E b d ≃ₜ capComplement d) := by
  let H := sideHomeomorph E b
  let f (p : side E b) : Sphere := (H p).val
  let val : side E b → Space := Subtype.val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp H.isEmbedding
  have hval : IsEmbedding val := IsEmbedding.subtypeVal
  have hTarget : capComplement d ⊆ range f := by
    intro q hq
    obtain ⟨p, hp⟩ := H.surjective ⟨q, capComplement_subset_uncut hd hq⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  have hSource : truncatedSide E b d ⊆ range val :=
    fun p hp => ⟨⟨p, hp.1⟩, rfl⟩
  have hset : val ⁻¹' truncatedSide E b d = f ⁻¹' capComplement d := by
    ext p
    have he : f p = quotientMap p.val := sideHomeomorph_val E hE b p
    change (p.val ∈ side E b ∧ quotientMap p.val ∈ capComplement d) ↔ f p ∈ capComplement d
    rw [he, and_iff_right p.property]
  exact ⟨(hval.homeomorphOfSubsetRange hSource).symm.trans
    ((Homeomorph.setCongr hset).trans (hf.homeomorphOfSubsetRange hTarget))⟩

theorem truncatedSide_pants (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    (b : Bool) {d : ℝ} (hd : 3 / 4 ≤ d) (hmax : d < 1) :
    Nonempty (truncatedSide E b d ≃ₜ Theta.pantsRegion) := by
  obtain ⟨F⟩ := truncatedSide_homeomorphic E hE b hmax
  obtain ⟨G⟩ := capComplement_pants hd hmax
  exact ⟨F.trans G⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideTruncation

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankInversion
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStrictBank
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideSets
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankLabels

open Set Topology
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitIndexedCap (lifted chart chart_cuff_iff mem_other_edge_false)
open SlitCapPolar (outerBank)
open SlitStrictBank (strictBank strictBank_preconnected)
open SlitBankInversion (bankMap bankMap_embedding inverse inverse_quotient inverse_ne_of_lt)
open SlitSideSets (Trivialization uncutPreimage side sides_union side_open sides_disjoint move_side)

private theorem upper_bank_has_label {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (E : Trivialization) (i : Fin 3) :
    ∃ b : Bool, ∀ w : outerBank d, w ∈ strictBank d → bankMap hd h₁ i false w ∈ side E b := by
  let f := bankMap hd h₁ i false
  have h₀ : 0 < d := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hd
  have hp : IsPreconnected (f '' strictBank d) :=
    (strictBank_preconnected h₀ h₁).image f
      (bankMap_embedding hd h₁ i false).continuous.continuousOn
  have hs : f '' strictBank d ⊆ side E false ∪ side E true := by
    rw [sides_union]
    rintro x ⟨w, hw, rfl⟩
    change quotientMap (chart hd h₁ i w.val).val ∉ ⋃ j, Matching.edge j
    intro he
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    by_cases hji : i = j
    · subst j
      have h : 1 < ‖w.val.val.val‖ := hw
      exact (ne_of_gt h) ((chart_cuff_iff hd h₁ i w.val).mp hj)
    · exact mem_other_edge_false hd h₁ hji (chart hd h₁ i w.val).property hj
  rcases hp.subset_or_subset (side_open E false) (side_open E true) (sides_disjoint E) hs with h | h
  · exact ⟨false, fun w hw => h ⟨w, hw, rfl⟩⟩
  · exact ⟨true, fun w hw => h ⟨w, hw, rfl⟩⟩

private theorem other_bank_eq_deck {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (i : Fin 3) (w : outerBank d) (hw : w ∈ strictBank d) :
    bankMap hd h₁ i true w = GlobalReciprocal.hyperelliptic (bankMap hd h₁ i false w) := by
  let x := bankMap hd h₁ i false w
  let y := bankMap hd h₁ i true w
  have he : SphereMarking.surface y = SphereMarking.surface x :=
    inverse_quotient hd h₁ i w.val
  have hf : y ∈ SphereMarking.surface ⁻¹' {SphereMarking.surface x} := he
  have hm : y ∈ ({x, GlobalReciprocal.hyperelliptic x} : Set Space) :=
    (congrArg (fun s : Set Space => y ∈ s) (SphereMarking.surface_fiber x)).mp hf
  rcases mem_insert_iff.mp hm with hy | hy
  · have hs : chart hd h₁ i (inverse w.val) = chart hd h₁ i w.val := Subtype.ext hy
    exact (inverse_ne_of_lt (show 1 < ‖w.val.val.val‖ from hw)
      ((chart hd h₁ i).injective hs)).elim
  · exact mem_singleton_iff.mp hy

/-- The strict banks occupy opposite sheet labels. The cyclic motion is
applied to the chart before comparing those labels. -/
theorem bank_labels {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) (i : Fin 3) :
    ∃ b : Bool, ∀ w : outerBank d, w ∈ strictBank d →
      bankMap hd h₁ i false w ∈ side E b ∧ bankMap hd h₁ i true w ∈ side E (!b) := by
  obtain ⟨b, hb⟩ := upper_bank_has_label hd h₁ E i
  refine ⟨b, fun w hw => ⟨hb w hw, ?_⟩⟩
  rw [other_bank_eq_deck hd h₁ i w hw]
  exact move_side E hE (hb w hw)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankLabels

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitClosedPaste
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapCompression
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCompressionCover
import Mathlib.Data.Fintype.Option

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitClosedPants

open Set Topology
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitSideSets (Trivialization uncutPreimage side)
open SlitSideTruncation (truncatedSide)
open SlitSphericalCaps (cap height caps_disjoint)
open SlitBankClosure (capSide outerLevel innerLevel trimmedCap)
open SlitCapCompression (exists_capCompression)
open SlitCompressionCover (core core_height source target)

private def patchMap {E : Trivialization} {b : Bool}
    (F : ∀ i : Fin 3, capSide E b outerLevel i ≃ₜ trimmedCap E b i) :
    ∀ j, source E b j ≃ₜ target E b j
  | none => Homeomorph.refl _
  | some i => F i

private theorem inverse_fixes_core {E : Trivialization} {b : Bool} {i : Fin 3}
    (F : capSide E b outerLevel i ≃ₜ trimmedCap E b i)
    (fix : ∀ x, height i (quotientMap x.val) ≤ outerLevel → (F x).val = x.val)
    (y : trimmedCap E b i) (hy : y.val ∈ core E b) : (F.symm y).val = y.val := by
  let x : capSide E b outerLevel i := ⟨y.val, y.property.1⟩
  have h : F x = y := Subtype.ext (fix x (core_height hy i))
  exact congrArg Subtype.val ((congrArg F.symm h).symm.trans (F.symm_apply_apply x))

private theorem forward_agrees {E : Trivialization} {b : Bool}
    (F : ∀ i : Fin 3, capSide E b outerLevel i ≃ₜ trimmedCap E b i)
    (fix : ∀ i x, height i (quotientMap x.val) ≤ outerLevel → (F i x).val = x.val)
    (j k : Option (Fin 3)) (x : Space) (hj : x ∈ source E b j) (hk : x ∈ source E b k) :
    (patchMap F j ⟨x, hj⟩).val = (patchMap F k ⟨x, hk⟩).val := by
  cases j with
  | none =>
    cases k with
    | none => rfl
    | some k => exact (fix k ⟨x, hk⟩ (core_height (show x ∈ core E b from hj) k)).symm
  | some j =>
    cases k with
    | none => exact fix j ⟨x, hj⟩ (core_height (show x ∈ core E b from hk) j)
    | some k =>
      by_cases he : j = k
      · subst k
        rfl
      · have h₁ : x ∈ capSide E b outerLevel j := hj
        have h₂ : x ∈ capSide E b outerLevel k := hk
        have hj' : quotientMap x ∈ cap outerLevel j := h₁.2
        have hk' : quotientMap x ∈ cap outerLevel k := h₂.2
        exact (disjoint_left.mp (caps_disjoint (le_rfl : 3 / 4 ≤ outerLevel) he) hj' hk').elim

private theorem backward_agrees {E : Trivialization} {b : Bool}
    (F : ∀ i : Fin 3, capSide E b outerLevel i ≃ₜ trimmedCap E b i)
    (fix : ∀ i x, height i (quotientMap x.val) ≤ outerLevel → (F i x).val = x.val)
    (j k : Option (Fin 3)) (x : Space) (hj : x ∈ target E b j) (hk : x ∈ target E b k) :
    ((patchMap F j).symm ⟨x, hj⟩).val = ((patchMap F k).symm ⟨x, hk⟩).val := by
  cases j with
  | none =>
    cases k with
    | none => rfl
    | some k => exact (inverse_fixes_core (F k) (fix k) ⟨x, hk⟩ hj).symm
  | some j =>
    cases k with
    | none => exact inverse_fixes_core (F j) (fix j) ⟨x, hj⟩ hk
    | some k =>
      by_cases he : j = k
      · subst k
        rfl
      · have h₁ : x ∈ trimmedCap E b j := hj
        have h₂ : x ∈ trimmedCap E b k := hk
        have hj' : quotientMap x ∈ cap outerLevel j := h₁.1.2
        have hk' : quotientMap x ∈ cap outerLevel k := h₂.1.2
        exact (disjoint_left.mp (caps_disjoint (le_rfl : 3 / 4 ≤ outerLevel) he) hj' hk').elim

/-- Push the three cuff circles into the corresponding outer caps and
keep the common core fixed. -/
theorem closedSide_homeomorphic (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) :
    ∀ b : Bool, Nonempty (closure (side E b) ≃ₜ truncatedSide E b (4 / 5)) := by
  intro b
  choose F hF using exists_capCompression E hE b
  exact ⟨SlitClosedPaste.pasteHomeomorph
    (SlitCompressionCover.source_covers E b) (SlitCompressionCover.target_covers E b)
    (SlitCompressionCover.source_subset E b) (SlitCompressionCover.target_subset E hE b)
    (patchMap F) (SlitCompressionCover.source_closed E b) (SlitCompressionCover.target_closed E b)
    (forward_agrees F hF) (backward_agrees F hF)⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitClosedPants

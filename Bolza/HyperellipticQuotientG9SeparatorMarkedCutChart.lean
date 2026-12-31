/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorMarkedPiece
public import Bolza.HyperellipticQuotientG9SeparatorCutPantsDouble
public import Bolza.HyperellipticQuotientG9SeparatorMarkedPantsSewing
import all Bolza.HyperbolicPants.PantsDescent
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorMarkedCutChart

open Set
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval (circlePoint)
open HyperbolicPants.Gluing HyperbolicPolygons.Hexagon
open HyperbolicPants.CuffPath (half)
open HyperellipticQuotientG9SeparatorCutPantsHalf (halfIn halfIn_val angleReal)
open HyperellipticQuotientG9SeparatorCutPantsDouble
open HyperellipticQuotientG9SeparatorCutSquareTorus (cutPants)
open HyperellipticQuotientG9SeparatorMarkedPantsSewing (cutEnd)
open HyperellipticQuotientG9SeparatorMarkedPiece
open HyperellipticQuotientG9SeparatorHalfRectangle
open HyperellipticQuotientG9SeparatorFlatSeams (flat_cuff_values)
open HyperellipticQuotientG9SeparatorHexagonArclength (segment_cuff)
open HyperbolicPants.PantsDescent

private theorem halfIn_cuff (b e : Bool) (p : HyperellipticQuotientG9SeparatorCutPantsHalf.half)
    (h : p.val.1 = if e then 2 else 0) :
    halfIn b p = cutEnd e (circlePoint (angleReal b p.val.2)) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    have hx : (halfIn b p).val.1.val = p.val.1 / 2 :=
      congrArg Prod.fst (halfIn_val b p)
    cases e
    · change p.val.1 = 0 at h
      change (halfIn b p).val.1.val = 0
      rw [hx, h]
      norm_num
    · change p.val.1 = 2 at h
      change (halfIn b p).val.1.val = 1
      rw [hx, h]
      norm_num
  · change (halfIn b p).val.2 = circlePoint (angleReal b p.val.2)
    exact congrArg (fun v : ℝ × UnitAddCircle => v.2) (halfIn_val b p)

private theorem cuffCoords (p : HyperellipticQuotientG9SeparatorCutPantsHalf.half)
    {x y : ℝ} (hx : x = 0 ∨ x = 2) (he : (flatChart p).val = (x, y)) : p.val = (x, y) := by
  obtain ⟨h₁, h₂⟩ := flatChart_cuff p hx
  have hr := h₁.mp (congrArg Prod.fst he)
  exact Prod.ext hr ((h₂ hr).symm.trans (congrArg Prod.snd he))

private theorem exists_piece_half (H : RightAngledHexagon) :
    ∃ B : Piece H ≃ₜ HyperellipticQuotientG9SeparatorCutPantsHalf.half,
      (∀ p, p ∈ seamSet H ↔ (B p).val.2 = 0 ∨ (B p).val.2 = 1) ∧
      (∀ t : unitInterval, (B (half H 1 t)).val = (0, t.val) ∧
        (B (half H 2 t)).val = (2, 1 - t.val)) := by
  obtain ⟨E, hE, he⟩ := exists_marked_piece H
  let B := E.trans flatChart.symm
  have hflat (p : Piece H) : flatChart (B p) = E p := flatChart.apply_symm_apply (E p)
  refine ⟨B, fun p => (he p).trans ?_, fun t => ?_⟩
  · rw [← hflat p]
    exact flatChart_seam (B p)
  · have h1 := (hE (cuffIndex 1) t).trans (flat_cuff_values t).1
    have h2 := (hE (cuffIndex 2) t).trans (flat_cuff_values t).2
    rw [segment_cuff, ← hflat] at h1 h2
    exact ⟨cuffCoords _ (Or.inl rfl) h1, cuffCoords _ (Or.inr rfl) h2⟩

/-- The cut cylinder is the actual seam double of a hyperbolic hexagon.
The formulas retain the two bank parameters on both hexagon copies. -/
theorem exists_pants_to_cut (H : RightAngledHexagon) :
    ∃ E : Pants H ≃ₜ cutPants,
      (∀ t : unitInterval, E (left H (half H 1 t)) =
        cutEnd false (circlePoint (angleReal false t.val))) ∧
      (∀ t : unitInterval, E (right H (half H 1 t)) =
        cutEnd false (circlePoint (angleReal true t.val))) ∧
      (∀ t : unitInterval, E (left H (half H 2 t)) =
        cutEnd true (circlePoint (angleReal false (1 - t.val)))) ∧
      (∀ t : unitInterval, E (right H (half H 2 t)) =
        cutEnd true (circlePoint (angleReal true (1 - t.val)))) := by
  obtain ⟨B, hB, hmark⟩ := exists_piece_half H
  let f (b : Bool) : Piece H → cutPants := halfIn b ∘ B
  have hf (b : Bool) : Continuous (f b) := (halfIn b).continuous.comp B.continuous
  have hfi (b : Bool) : Function.Injective (f b) := (halfIn_injective b).comp B.injective
  have hcross (p q : Piece H) : f false p = f true q ↔ p = q ∧ p ∈ seamSet H := by
    change halfIn false (B p) = halfIn true (B q) ↔ _
    rw [halfIn_cross, B.injective.eq_iff, hB]
  have hcover : range (f false) ∪ range (f true) = univ := by
    simpa only [f, range_comp, B.surjective.range_eq, image_univ] using halfIn_cover
  let E := homeomorph_of_pieces H (f false) (f true) (hf false) (hf true)
    (hfi false) (hfi true) hcross hcover
  have hleft (p : Piece H) : E (left H p) = f false p := by
    unfold E homeomorph_of_pieces
    rfl
  have hright (p : Piece H) : E (right H p) = f true p := by
    unfold E homeomorph_of_pieces
    rfl
  have hLower (b : Bool) (t : unitInterval) : f b (half H 1 t) =
      cutEnd false (circlePoint (angleReal b t.val)) := by
    change halfIn b (B (half H 1 t)) = _
    have hm := (hmark t).1
    exact (halfIn_cuff b false _ (congrArg Prod.fst hm)).trans
      (congrArg (fun y => cutEnd false (circlePoint (angleReal b y))) (congrArg Prod.snd hm))
  have hUpper (b : Bool) (t : unitInterval) : f b (half H 2 t) =
      cutEnd true (circlePoint (angleReal b (1 - t.val))) := by
    change halfIn b (B (half H 2 t)) = _
    have hm := (hmark t).2
    exact (halfIn_cuff b true _ (congrArg Prod.fst hm)).trans
      (congrArg (fun y => cutEnd true (circlePoint (angleReal b y))) (congrArg Prod.snd hm))
  exact ⟨E, fun t => (hleft _).trans (hLower false t), fun t => (hright _).trans (hLower true t),
    fun t => (hleft _).trans (hUpper false t), fun t => (hright _).trans (hUpper true t)⟩

end Bolza.HyperellipticQuotientG9SeparatorMarkedCutChart

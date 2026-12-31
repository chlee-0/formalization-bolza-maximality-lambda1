/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandRectangle
public import Bolza.CutMeshPlanarNormalBandWindowMatch
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandSideLabels

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalCircleChords CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandRectangle
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalLevelWindow

private theorem constant_on_two_values {r : ℝ} (f : LevelInterval r → ℝ)
    (hf : Continuous f) (hends : ∀ t, f t = 0 ∨ f t = 1) (s t : LevelInterval r) : f s = f t := by
  letI levelsConnected : PreconnectedSpace (LevelInterval r) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc : IsPreconnected (Icc (-r) r))
  have hcross (s₀ s₁ : LevelInterval r) (h₀ : f s₀ = 0) (h₁ : f s₁ = 1) : False := by
    have hzero : (0 : ℝ) ∈ range f := ⟨s₀, h₀⟩
    have hone : (1 : ℝ) ∈ range f := ⟨s₁, h₁⟩
    obtain ⟨z, hz⟩ := (isPreconnected_range hf).ordConnected.out hzero hone
      (show (1 / 2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, by norm_num⟩)
    rcases hends z with hz₀ | hz₁
    · rw [hz₀] at hz
      norm_num at hz
    · rw [hz₁] at hz
      norm_num at hz
  rcases hends s with hs | hs <;> rcases hends t with ht | ht
  · exact hs.trans ht.symm
  · exact (hcross s t hs ht).elim
  · exact (hcross t s ht hs).elim
  · exact hs.trans ht.symm

private theorem one_fixed_side {p q : ℂ} {r : ℝ} (hr : 0 < r)
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r))
    (hF : ∀ t u, chordSide p q (F (t, u)).val = t.val ∧
      ((F (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (a : LevelInterval r → ℂ) (ha : Continuous a)
    (harim : ∀ t, a t ∈ sphere (0 : ℂ) 1) (halevel : ∀ t, chordSide p q (a t) = t.val) :
    ∃ u : unitInterval, (u = 0 ∨ u = 1) ∧ ∀ t, (F (t, u)).val = a t := by
  let A (t : LevelInterval r) : ↥(closedBand p q r) := ⟨a t, sphere_subset_closedBall (harim t), by
    change |chordSide p q (a t)| ≤ r
    rw [halevel]
    exact abs_le.mpr t.property⟩
  let P (t : LevelInterval r) := F.symm (A t)
  have hP (t : LevelInterval r) : (F (P t)).val = a t :=
    congrArg Subtype.val (F.apply_symm_apply (A t))
  have hfst (t : LevelInterval r) : (P t).1 = t := Subtype.ext (calc
    (P t).1.val = chordSide p q (F (P t)).val := (hF (P t).1 (P t).2).1.symm
    _ = chordSide p q (a t) := congrArg (chordSide p q) (hP t)
    _ = t.val := halevel t)
  have hsnd (t : LevelInterval r) : (P t).2 = 0 ∨ (P t).2 = 1 :=
    (hF (P t).1 (P t).2).2.mp (by rw [show (F ((P t).1, (P t).2)).val = a t from hP t]; exact harim t)
  have hC : Continuous (fun t => (P t).2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp (F.symm.continuous.comp (ha.subtype_mk _)))
  have hconst (t : LevelInterval r) : (P t).2 = (P (levelZero hr)).2 := by
    apply Subtype.ext
    exact constant_on_two_values _ hC
      (fun z => (hsnd z).imp (congrArg Subtype.val) (congrArg Subtype.val)) t (levelZero hr)
  refine ⟨(P (levelZero hr)).2, hsnd _, fun t => ?_⟩
  have ht : P t = (t, (P (levelZero hr)).2) := Prod.ext (hfst t) (hconst t)
  rw [← ht, hP]

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- The two sides of a matched band rectangle carry fixed distinct endpoint
labels and the actual original slot parameters at each level. -/
theorem exists_slot_labelled_band_rectangle (R : CellRealization K M)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ x : TreeCut R removed, (E x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim R removed)
    (p q : RetainedSlot M removed) {r : ℝ} (B : BandWindowMatch R E hE p q r) :
    let P := roundPoint (circleMidpoint R E hE p)
    let Q := roundPoint (circleMidpoint R E hE q)
    ∃ F : (LevelInterval B.width × unitInterval) ≃ₜ ↥(closedBand P Q B.width),
      (∀ t u, chordSide P Q (F (t, u)).val = t.val ∧
        ((F (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)) ∧
      ∃ u w : unitInterval, (u = 0 ∨ u = 1) ∧ (w = 0 ∨ w = 1) ∧ u ≠ w ∧
        ∀ t, (F (t, u)).val = roundSlot R E hE p (edgeInterval.symm (B.leftParam t)) ∧
          (F (t, w)).val = roundSlot R E hE q (edgeInterval.symm (B.rightParam t)) := by
  let P := roundPoint (circleMidpoint R E hE p)
  let Q := roundPoint (circleMidpoint R E hE q)
  obtain ⟨F, hF⟩ := exists_band_rectangle P Q B.width B.positive B.secant_open
  let a := roundSlot R E hE p ∘ edgeInterval.symm ∘ B.leftParam
  let d := roundSlot R E hE q ∘ edgeInterval.symm ∘ B.rightParam
  have hWindow : Continuous windowParameter := continuous_subtypeVal.subtype_mk _
  have hW : Continuous (windowParameter ∘ B.levels) := hWindow.comp B.levels.continuous
  have hcont (g : unitInterval ≃ₜ unitInterval) (s : LevelInterval B.width → unitInterval)
      (h : ∀ t, g (s t) = windowParameter (B.levels t)) : Continuous s := by
    have hs : s = g.symm ∘ windowParameter ∘ B.levels := funext fun t =>
      (g.symm_apply_apply (s t)).symm.trans (congrArg g.symm (h t))
    rw [hs]
    exact g.symm.continuous.comp hW
  have ha : Continuous a := (roundSlot_continuous R E hE p).comp
    (edgeInterval.symm.continuous.comp (hcont B.leftMap B.leftParam B.left_match))
  have hd : Continuous d := (roundSlot_continuous R E hE q).comp
    (edgeInterval.symm.continuous.comp (hcont B.rightMap B.rightParam B.right_match))
  obtain ⟨u, hu, hU⟩ := one_fixed_side B.positive F hF a ha
    (fun _ => roundSlot_mem_sphere R E hE p _) B.left_level
  obtain ⟨w, hw, hV⟩ := one_fixed_side B.positive F hF d hd
    (fun _ => roundSlot_mem_sphere R E hE q _) B.right_level
  refine ⟨F, hF, u, w, hu, hw, ?_, fun t => ⟨hU t, hV t⟩⟩
  intro huw
  let z := levelZero B.positive
  obtain ⟨w', hw', hne⟩ : ∃ w' : unitInterval, (w' = 0 ∨ w' = 1) ∧ w' ≠ u := by
    rcases hu with hu₀ | hu₁
    · exact ⟨1, Or.inr rfl, fun h => one_ne_zero (congrArg Subtype.val (h.trans hu₀))⟩
    · exact ⟨0, Or.inl rfl, fun h => zero_ne_one (congrArg Subtype.val (h.trans hu₁))⟩
  have hz : (F (z, w')).val ∈ range a ∪ range d := by
    change (F (z, w')).val ∈
      range (roundSlot R E hE p ∘ edgeInterval.symm ∘ B.leftParam) ∪
        range (roundSlot R E hE q ∘ edgeInterval.symm ∘ B.rightParam)
    rw [B.trace_exact]
    exact ⟨(F (z, w')).property, (hF z w').2.mpr hw'⟩
  rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact hne (congrArg Prod.snd (F.injective (Subtype.ext (ht.symm.trans (hU t).symm))))
  · exact hne ((congrArg Prod.snd (F.injective (Subtype.ext (ht.symm.trans (hV t).symm)))).trans huw.symm)

end Bolza.CutMeshPlanarNormalBandSideLabels

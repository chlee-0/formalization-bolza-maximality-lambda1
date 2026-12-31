/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalHalfBandEndSource
import all Bolza.CutMeshPlanarNormalChamberAttachArc
import all Bolza.CutMeshPlanarNormalChamberAttachmentFibres
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalOppositeSeamLifts

open Set Metric Function
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRimGerms
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalChamberAttachArc
open CutMeshPlanarNormalChamberAttachmentFibres CutMeshPlanarNormalChamberEnds
open CutMeshPlanarNormalChamberPatchPieces CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalHalfBandEndSource
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}

private theorem middle_frontier_piece_label
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (i : ι)
    (k : Option (ι × Bool))
    (hk : (F i (extremeLevel (hr i) (s i), bandMiddle)).val ∈ frontierPiece F s k) :
    ∃ b, k = some (i, b) := by
  rcases k with _ | ⟨j, b⟩
  · have hm := (hR i (extremeLevel (hr i) (s i)) bandMiddle).mp hk
    exact (hm.elim bandMiddle_ne_endpoints.1 bandMiddle_ne_endpoints.2).elim
  · have hj : (F i (extremeLevel (hr i) (s i), bandMiddle)).val ∈
        bandEnd (p j) (q j) (r j) (s j) := hk.2
    have he : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) (F i (extremeLevel (hr i) (s i), bandMiddle)).property
        (bandEnd_subset_band _ _ (hr j) (s j) hj)
    exact ⟨b, congrArg (fun k => some (k, b)) he.symm⟩

private theorem opposite_half_labels_of_disjoint_arcs
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (i : ι) (b d : Bool) {x y : ℂ}
    (a : Path x (F i (extremeLevel (hr i) (s i), bandMiddle)).val)
    (c : Path (F i (extremeLevel (hr i) (s i), bandMiddle)).val y)
    (ha : Injective a) (hc : Injective c)
    (hdis : Disjoint (a '' Ioo (0 : unitInterval) 1) (range c))
    (hla : range a ⊆ frontierPiece F s (some (i, b)))
    (hlc : range c ⊆ frontierPiece F s (some (i, d))) :
    d = !b := by
  have hne : d ≠ b := by
    intro h
    subst d
    let l := extremeLevel (hr i) (s i)
    let H := halfBandEndPath F i l b
    have hd : range H = frontierPiece F s (some (i, b)) := halfBandEndPath_range F hF hr s i b
    obtain ⟨t, u, ht₀, ht₁, he⟩ := overlapping_from_start H
      (halfBandEndPath_injective F i l b) a c a.continuous c.continuous ha hc
      (hd.symm ▸ hla) (hd.symm ▸ hlc) (Or.inr a.target) (Or.inl c.source)
    have hlt₀ : (0 : unitInterval) < t := lt_of_le_of_ne t.property.1 (Ne.symm ht₀)
    have hlt₁ : t < (1 : unitInterval) := lt_of_le_of_ne t.property.2 ht₁
    exact Set.disjoint_left.mp hdis ⟨t, ⟨hlt₀, hlt₁⟩, rfl⟩ ⟨u, he.symm⟩
  cases b <;> cases d <;> simp_all

/-- At a transverse middle mark, two adjacent embedded frontier arcs
approach through opposite half-ends. Their source lifts keep the two
depth-one copies and preserve every point of both arc parameters. -/
theorem exists_opposite_middle_arc_lifts
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (i : ι) {x y : ℂ}
    (a : Path x (F i (extremeLevel (hr i) (s i), bandMiddle)).val)
    (c : Path (F i (extremeLevel (hr i) (s i), bandMiddle)).val y)
    (ha : Injective a) (hc : Injective c)
    (hdis : Disjoint (a '' Ioo (0 : unitInterval) 1) (range c))
    (k j : Option (ι × Bool))
    (hka : a '' Ioo (0 : unitInterval) 1 ⊆ frontierPiece F s k)
    (hjc : c '' Ioo (0 : unitInterval) 1 ⊆ frontierPiece F s j) :
    ∃ (b : Bool) (f g : unitInterval → BandAttachment F),
      Continuous f ∧ Continuous g ∧
      (∀ t, attachedBandMap F (fun j v w => (hF j v w).2) (f t) = includeComplex (a t)) ∧
      (∀ t, attachedBandMap F (fun j v w => (hF j v w).2) (g t) = includeComplex (c t)) ∧
      f 1 = bandMiddleSource F i b (extremeLevel (hr i) (s i)) ∧
      g 0 = bandMiddleSource F i (!b) (extremeLevel (hr i) (s i)) := by
  let hR (j : ι) (t : LevelInterval (r j)) (u : unitInterval) := (hF j t u).2
  have H (j : ι) (t : LevelInterval (r j)) (u : unitInterval) := (hF j t u).1
  have hka' := closed_contains_arc a (frontierPiece_closed F s k) hka
  have hjc' := closed_contains_arc c (frontierPiece_closed F s j) hjc
  obtain ⟨b, rfl⟩ := middle_frontier_piece_label F hR hd hr s i k (a.target ▸ hka' 1)
  obtain ⟨d, rfl⟩ := middle_frontier_piece_label F hR hd hr s i j (c.source ▸ hjc' 0)
  have hla : range a ⊆ frontierPiece F s (some (i, b)) := by
    rintro _ ⟨t, rfl⟩
    exact hka' t
  have hlc : range c ⊆ frontierPiece F s (some (i, d)) := by
    rintro _ ⟨t, rfl⟩
    exact hjc' t
  have he := opposite_half_labels_of_disjoint_arcs F H hr s i b d a c ha hc hdis hla hlc
  obtain ⟨f, hfc, hf, hfe⟩ := exists_labelled_halfBand_end_lift F H hR hr s i b a hla
  obtain ⟨g, hgc, hg, hge⟩ := exists_labelled_halfBand_end_lift F H hR hr s i d c hlc
  exact ⟨b, f, g, hfc, hgc, hf, hg, hfe 1 a.target, (hge 0 c.source).trans
    (congrArg (fun d => bandMiddleSource F i d (extremeLevel (hr i) (s i))) he)⟩

end Bolza.CutMeshPlanarNormalOppositeSeamLifts

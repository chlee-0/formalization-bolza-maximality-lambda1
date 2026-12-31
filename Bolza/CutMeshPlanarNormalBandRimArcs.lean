/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandRectangle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandRimArcs

open Set Metric Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandRectangle

private theorem bandSide_closedEmbedding {p q : ℂ} {r : ℝ}
    (H : (↥(Icc (-r) r) × unitInterval) ≃ₜ ↥(closedBand p q r)) (u : unitInterval) :
    IsClosedEmbedding (fun t => (H (t, u)).val) := by
  letI intervalCompact : CompactSpace ↥(Icc (-r) r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous (fun t => (H (t, u)).val) :=
    continuous_subtypeVal.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  exact hc.isClosedEmbedding (fun _ _ h => congrArg Prod.fst (H.injective (Subtype.ext h)))

private theorem exists_rim_side_at_level {p q : ℂ} {r : ℝ}
    (H : (↥(Icc (-r) r) × unitInterval) ≃ₜ ↥(closedBand p q r))
    (hH : ∀ t u, chordSide p q (H (t, u)).val = t.val ∧
      ((H (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1))
    (t : ↥(Icc (-r) r)) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hlevel : chordSide p q z = t.val) :
    ∃ u : unitInterval, (u = 0 ∨ u = 1) ∧ (H (t, u)).val = z := by
  have hzB : z ∈ closedBand p q r := by
    refine ⟨sphere_subset_closedBall hz, ?_⟩
    change |chordSide p q z| ≤ r
    rw [hlevel]
    exact abs_le.mpr t.property
  obtain ⟨⟨s, u⟩, hu⟩ := H.surjective ⟨z, hzB⟩
  have he : (H (s, u)).val = z := congrArg Subtype.val hu
  have hs : s = t := Subtype.ext
    ((hH s u).1.symm.trans ((congrArg (chordSide p q) he).trans hlevel))
  subst s
  have hR : (H (t, u)).val ∈ sphere (0 : ℂ) 1 := by rw [he]; exact hz
  exact ⟨u, (hH t u).2.mp hR, he⟩

/-- The circular trace of a forest band consists of two disjoint level
arcs. Their zero-level marks are the original chord ends. -/
theorem exists_centered_band_rim_arcs {p q : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hq : q ∈ sphere (0 : ℂ) 1) (hpq : p ≠ q) (r : ℝ) (hr : 0 < r)
    (hsecant : ∀ t ∈ Icc (-r) r, ∃ z ∈ ball (0 : ℂ) 1, chordSide p q z = t) :
    let I := ↥(Icc (-r) r)
    let t₀ : I := ⟨0, neg_nonpos.mpr hr.le, hr.le⟩
    ∃ a b : I → ℂ, IsClosedEmbedding a ∧ IsClosedEmbedding b ∧
      Disjoint (range a) (range b) ∧
      range a ∪ range b = closedBand p q r ∩ sphere 0 1 ∧
      a t₀ = p ∧ b t₀ = q ∧
      ∀ t, chordSide p q (a t) = t.val ∧ chordSide p q (b t) = t.val := by
  obtain ⟨H, hH⟩ := exists_band_rectangle p q r hr hsecant
  let t₀ : ↥(Icc (-r) r) := ⟨0, neg_nonpos.mpr hr.le, hr.le⟩
  have hp₀ : chordSide p q p = t₀.val := by simp [chordSide, t₀]
  have hq₀ : chordSide p q q = t₀.val := by
    change chordSide p q q = 0
    rw [chordSide, div_self (sub_ne_zero.mpr hpq.symm), Complex.one_im]
  obtain ⟨u, hu, hP⟩ := exists_rim_side_at_level H hH t₀ hp hp₀
  obtain ⟨v, hv, hQ⟩ := exists_rim_side_at_level H hH t₀ hq hq₀
  have hne : u ≠ v := fun h => hpq (hP.symm.trans ((congrArg (fun w => (H (t₀, w)).val) h).trans hQ))
  have hall (w : unitInterval) (hw : w = 0 ∨ w = 1) : w = u ∨ w = v := by
    rcases hu with hU | hU <;> rcases hv with hV | hV
    · exact (hne (hU.trans hV.symm)).elim
    · simpa only [hU, hV] using hw
    · simpa only [hU, hV, or_comm] using hw
    · exact (hne (hU.trans hV.symm)).elim
  refine ⟨(fun t => (H (t, u)).val), (fun t => (H (t, v)).val), bandSide_closedEmbedding H u,
    bandSide_closedEmbedding H v, ?_, ?_, hP, hQ, fun t => ⟨(hH t u).1, (hH t v).1⟩⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨t, ht⟩ ⟨s, hs⟩
    exact hne (congrArg Prod.snd (H.injective (Subtype.ext (ht.trans hs.symm))))
  · ext z
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨(H (t, u)).property, (hH t u).2.mpr hu⟩
      · exact ⟨(H (t, v)).property, (hH t v).2.mpr hv⟩
    · intro hz
      obtain ⟨⟨t, w⟩, hw⟩ := H.surjective ⟨z, hz.1⟩
      have he : (H (t, w)).val = z := congrArg Subtype.val hw
      have hR : (H (t, w)).val ∈ sphere (0 : ℂ) 1 := by rw [he]; exact hz.2
      have hW := (hH t w).2.mp hR
      rcases hall w hW with h | h
      · exact Or.inl ⟨t, by simpa only [h] using he⟩
      · exact Or.inr ⟨t, by simpa only [h] using he⟩

end Bolza.CutMeshPlanarNormalBandRimArcs

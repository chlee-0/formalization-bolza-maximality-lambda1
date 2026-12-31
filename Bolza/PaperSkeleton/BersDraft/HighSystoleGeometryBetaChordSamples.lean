/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAxisNeighborhood
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCollarGerms
import Bolza.PaperSkeleton.MetricPants.NativeSeamChambers
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChordSamples

open Set Model Geodesics ClosedGeodesics
open Straightening.Carriers HyperbolicPolygons.Lines ThinPartNativeHalfspaces
open MetricPants.LiftedSupports MetricPants.NativeSeamChambers
open PeakTraceLemmasWallContact
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedHalfTubes
open HighSystoleGeometryBetaWallReadout HighSystoleGeometryBetaAffineSigns
open HighSystoleGeometryBetaAxisNeighborhood HighSystoleGeometryBetaCollarGerms
open scoped UpperHalfPlane

private theorem score_test_of_carrier (L : GeodesicLine) {x y : ℍ} (hx : x ∉ L.carrier) :
    0 < score L x * score L y ↔ y ∈ connectedComponentIn L.carrierᶜ x := by
  let M : Unit → GeodesicLine := fun _ => L
  have he : removedLines (univ : Set ℍ) M = L.carrierᶜ := by
    ext z
    simp [removedLines, M]
  have hm : x ∈ removedLines (univ : Set ℍ) M := by
    rw [he]
    exact hx
  rw [← he, component_eq_sameSides _ _ (fun _ _ _ => mem_univ _) hm]
  simp [sameSides, orientedScore, score, M]

private theorem chord_same_strict_sign (L : GeodesicLine) (z : Bool → ℍ)
    (h : 0 < score L (z false) * score L (z true)) (t : unitInterval) (b : Bool) :
    0 < score L (z b) * score L (pathPoint (z false) (z true) t) := by
  have he (s : ℝ) : s * score L (pathPoint (z false) (z true) t) =
      (1 - (t : ℝ)) * (s * score L (z false)) + (t : ℝ) * (s * score L (z true)) := by
    rw [score_pathPoint]
    ring
  rw [he]
  have hl : 0 < score L (z b) * score L (z false) := by
    cases b
    · exact mul_self_pos.mpr (fun hz => by rw [hz, zero_mul] at h; exact (lt_irrefl _) h)
    · rwa [mul_comm]
  have hr : 0 < score L (z b) * score L (z true) := by
    cases b
    · exact h
    · exact mul_self_pos.mpr (fun hz => by rw [hz, mul_zero] at h; exact (lt_irrefl _) h)
  have ht := t.property.1
  have ht' := sub_nonneg.mpr t.property.2
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (score L (z b) * score L (z false))
    (score L (z b) * score L (z true))) ht'
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (score L (z b) * score L (z false))
    (score L (z b) * score L (z true))) ht
  nlinarith only [h₁, h₂, lt_min hl hr]

private theorem same_sign_trans {a b c : ℝ} (hab : 0 < a * b) (hbc : 0 < b * c) :
    0 < a * c := by
  rcases mul_pos_iff.mp hab with h | h <;> rcases mul_pos_iff.mp hbc with j | j
  · exact mul_pos h.1 j.2
  · exact (h.2.not_gt j.1).elim
  · exact (h.2.not_gt j.1).elim
  · exact mul_pos_of_neg_of_neg h.1 j.2

private theorem match_opposite_pair (s : Bool → ℝ) (hs : s false * s true < 0)
    {t : ℝ} (ht : t ≠ 0) : ∃ b, 0 < s b * t := by
  rcases mul_neg_iff.mp hs with h | h <;> rcases lt_or_gt_of_ne ht with h' | h'
  · exact ⟨true, mul_pos_of_neg_of_neg h.2 h'⟩
  · exact ⟨false, mul_pos h.1 h'⟩
  · exact ⟨false, mul_pos_of_neg_of_neg h.1 h'⟩
  · exact ⟨true, mul_pos h.2 h'⟩

/-- A chord between the old-cuff anchors crosses the selected wall.
The two local half-collar samples retain the matching anchor's
affine signs at every wall in the native family. -/
theorem exists_canonical_collar_samples {X : Surface} {g : X.group} {β : SimpleGeodesic X}
    (A : AxisData X g) (C : Collars (fun _ : Fin 1 => β))
    (hg : g ≠ 1) (hnc : ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹))
    (hβ : X.projection '' carrier g = range β.path)
    (L : X.group → GeodesicLine) (hL : ∀ k, (L k).carrier = (k : ℍ ≃ᵢ ℍ) '' carrier g)
    (z : Bool → ℍ) (hz : ∀ b, X.projection (z b) ∉ range β.path)
    (hsep : wallRe A 1 (z false) * wallRe A 1 (z true) < 0)
    (hsame : ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g ≠ carrier g →
      0 < wallRe A k (z false) * wallRe A k (z true)) :
    ∃ (u : Bool → ℍ) (d : Bool → Bool),
      (∀ b, X.projection (u b) ∈ range (halfMap C (le_rfl : (0 : ℝ) ≤ 0) (0, b))) ∧
      ∀ b k, 0 < score (L k) (z (d b)) * score (L k) (u b) := by
  have hpre := cuff_preimage_of_axis β hβ
  have hwall (k : X.group) : (L k).carrier ⊆ X.projection ⁻¹' range β.path := by
    rw [hL k, ← hpre]
    exact subset_iUnion (fun j : X.group => (j : ℍ ≃ᵢ ℍ) '' carrier g) k
  have hzk (b : Bool) (k : X.group) : z b ∉ (L k).carrier := fun h => hz b (hwall k h)
  let P (t : unitInterval) := pathPoint (z false) (z true) t
  have hP : Continuous P := pathPoint_continuous _ _
  have hP₀ : P 0 = z false := pathPoint_start _ _
  have hP₁ : P 1 = z true := pathPoint_end _ _
  have hf := wallRe_continuous A 1
  have hroot : ∃ t : unitInterval, wallRe A 1 (P t) = 0 := by
    rcases mul_neg_iff.mp hsep with h | h
    · have hh : (0 : ℝ) ∈ Icc (wallRe A 1 (P 1)) (wallRe A 1 (P 0)) := by
        rw [hP₁, hP₀]
        exact ⟨h.2.le, h.1.le⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 (hf.comp hP) hh
      exact ⟨t, ht⟩
    · have hh : (0 : ℝ) ∈ Icc (wallRe A 1 (P 0)) (wallRe A 1 (P 1)) := by
        rw [hP₀, hP₁]
        exact ⟨h.1.le, h.2.le⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 (hf.comp hP) hh
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hroot
  let w := P t
  have hone : ((1 : X.group) : ℍ ≃ᵢ ℍ) '' carrier g = carrier g := image_id _
  have hw : w ∈ carrier g := hone ▸ (wallRe_zero_iff A 1 w).mp ht
  have hwβ : X.projection w ∈ range β.path := hβ ▸ mem_image_of_mem _ hw
  obtain ⟨U, hU, hUc, hwU, hUd⟩ := exists_isolated_axis_neighborhood A hg hnc hw
  have hzero (v : ℍ) (hv : v ∈ U) : wallRe A 1 v = 0 ↔ X.projection v ∈ range β.path := by
    rw [wallRe_zero_iff A 1 v, hone]
    constructor
    · exact fun h => hβ ▸ mem_image_of_mem _ h
    · intro h
      have hh : v ∈ ⋃ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g := by
        rw [hpre]
        exact h
      obtain ⟨k, hk⟩ := mem_iUnion.mp hh
      by_cases he : (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g
      · exact he ▸ hk
      · exact (Set.disjoint_left.mp (hUd k he) hv hk).elim
  obtain ⟨hpos, hneg⟩ := axis_mem_strict_side_closures A hw
  obtain ⟨u₀, u₁, hu₀, hu₁, h₀, h₁, hs⟩ :=
    exists_half_collar_germs C hwβ hU hwU hf hzero hpos hneg
  let u (b : Bool) := if b then u₁ else u₀
  have hu (b : Bool) : u b ∈ U := by
    cases b
    · exact hu₀
    · exact hu₁
  have hn (b : Bool) : wallRe A 1 (u b) ≠ 0 := by
    intro he
    cases b
    · change wallRe A 1 u₀ = 0 at he
      rw [he, zero_mul] at hs
      exact (lt_irrefl _) hs
    · change wallRe A 1 u₁ = 0 at he
      rw [he, mul_zero] at hs
      exact (lt_irrefl _) hs
  choose d hd using fun b => match_opposite_pair (fun b => wallRe A 1 (z b)) hsep (hn b)
  refine ⟨u, d, ?_, ?_⟩
  · intro b
    cases b
    · exact h₀
    · exact h₁
  · intro b k
    by_cases he : (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g
    · have hEq : (L k).carrier = (L 1).carrier := (hL k).trans (he.trans (hone.symm.trans (hL 1).symm))
      apply (score_test_of_carrier (L k) (hzk (d b) k)).mpr
      rw [hEq]
      apply (score_test_of_carrier (L 1) (hzk (d b) 1)).mp
      exact (affine_score_product_pos_iff A 1 (L 1) (hL 1) (hzk (d b) 1)).mpr (hd b)
    · have hnscore (v : ℍ) (hv : v ∈ U) : score (L k) v ≠ 0 := by
        intro he'
        exact Set.disjoint_left.mp (hUd k he) hv ((hL k) ▸ (score_zero_iff (L k) v).mp he')
      have hwu : 0 < score (L k) w * score (L k) (u b) := by
        rcases hUc.mapsTo_Ioi_or_Iio (score_continuous (L k)).continuousOn hnscore with h | h
        · exact mul_pos (h hwU) (h (hu b))
        · exact mul_pos_of_neg_of_neg (h hwU) (h (hu b))
      have hscore := (affine_score_product_pos_iff A k (L k) (hL k) (hzk false k)).mpr (hsame k he)
      exact same_sign_trans (chord_same_strict_sign (L k) z hscore t (d b)) hwu

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChordSamples

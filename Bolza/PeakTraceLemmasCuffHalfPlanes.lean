/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTraceLemmasWallContact
public import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasCuffHalfPlanes

open Set HyperbolicPolygons.Lines ThinPartNativeHalfspaces
open Bolza.PeakTraceLemmasWallContact
open PaperSkeleton.MetricPants.LorentzLineMotion
open scoped UpperHalfPlane

/-- The open half-plane of a lifted cuff on the side of the given point. -/
def halfPlane (L : GeodesicLine) (u : ℍ) : Set ℍ :=
  {z | 0 < score L u * score L z}

private def chord (u v : ℍ) : Path u v :=
  ⟨⟨pathPoint u v, pathPoint_continuous _ _⟩, pathPoint_start _ _, pathPoint_end _ _⟩

private theorem oriented_score_chord (L : GeodesicLine) (r : ℝ) (x y : ℍ) (t : unitInterval) :
    r * score L (chord x y t) =
    (1 - (t : ℝ)) * (r * score L x) + (t : ℝ) * (r * score L y) := by
  change r * score L (pathPoint x y t) = _
  rw [score_pathPoint]
  ring

private theorem chord_in_halfPlane (L : GeodesicLine) (u : ℍ) {x y : ℍ}
    (hx : x ∈ halfPlane L u) (hy : y ∈ halfPlane L u) (t : unitInterval) :
    chord x y t ∈ halfPlane L u := by
  change 0 < score L u * score L x at hx
  change 0 < score L u * score L y at hy
  change 0 < score L u * score L (chord x y t)
  rw [oriented_score_chord]
  have ht := t.property.1
  have ht' := sub_nonneg.mpr t.property.2
  have h₀ := mul_le_mul_of_nonneg_left (min_le_left (score L u * score L x)
    (score L u * score L y)) ht'
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right (score L u * score L x)
    (score L u * score L y)) ht
  nlinarith only [h₀, h₁, lt_min hx hy]

private theorem exists_avoiding_path_iff (L : GeodesicLine) {u z : ℍ} (hu : u ∉ L.carrier) :
    z ∈ halfPlane L u ↔ ∃ P : Path u z, ∀ t, P t ∉ L.carrier := by
  constructor
  · intro hz
    have hu₀ : score L u ≠ 0 := fun h => hu ((score_zero_iff L _).mp h)
    refine ⟨chord u z, fun t ht => ?_⟩
    have hs : 0 < score L u * score L (chord u z t) :=
      chord_in_halfPlane L u (mul_self_pos.mpr hu₀) hz t
    rw [(score_zero_iff _ _).mpr ht, mul_zero] at hs
    exact (lt_irrefl 0) hs
  · rintro ⟨P, hP⟩
    have hz : z ∉ L.carrier := P.target ▸ hP 1
    have hs : score L u * score L z ≠ 0 := mul_ne_zero
      (fun h => hu ((score_zero_iff L _).mp h)) (fun h => hz ((score_zero_iff L _).mp h))
    rcases lt_or_gt_of_ne hs with h | h
    · obtain ⟨t, ht⟩ := path_hits_wall_of_score_product_neg L P h
      exact (hP t ht).elim
    · exact h

/-- Transport a strict half-plane together with its marking point. -/
theorem image_halfPlane (e : ℍ ≃ᵢ ℍ) (L : GeodesicLine) {u : ℍ} (hu : u ∉ L.carrier) :
    e '' halfPlane L u = halfPlane (transportLine e L) (e u) := by
  let M := transportLine e L
  have hM : M.carrier = e '' L.carrier := transportLine_carrier e L
  have he (z : ℍ) : e z ∈ M.carrier ↔ z ∈ L.carrier := by
    rw [hM, e.injective.mem_set_image]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨P, hP⟩ := (exists_avoiding_path_iff L hu).mp hy
    exact (exists_avoiding_path_iff M (fun h => hu ((he u).mp h))).mpr
      ⟨P.map e.continuous, fun t ht => hP t ((he (P t)).mp ht)⟩
  · intro hz
    obtain ⟨P, hP⟩ := (exists_avoiding_path_iff M (fun h => hu ((he u).mp h))).mp hz
    refine ⟨e.symm z, (exists_avoiding_path_iff L hu).mpr ?_, e.apply_symm_apply z⟩
    refine ⟨(P.map e.symm.continuous).cast (e.symm_apply_apply u).symm rfl, ?_⟩
    intro t ht
    have h := (he (e.symm (P t))).mpr ht
    rw [e.apply_symm_apply] at h
    exact hP t h

private theorem pos_score_of_path (L : GeodesicLine) (r : ℝ) {x y : ℍ} (P : Path x y)
    (hx : 0 < r * score L x) (hoff : ∀ t, P t ∉ L.carrier) :
    0 < r * score L y := by
  have h₁ : score L y ≠ 0 := fun h => hoff 1 ((score_zero_iff L _).mp (P.target.symm ▸ h))
  have h₂ : r ≠ 0 := by rintro rfl; simp at hx
  rcases lt_or_gt_of_ne (mul_ne_zero h₂ h₁) with hy | hy
  · have hh := mul_neg_of_pos_of_neg hx hy
    have hprod : score L x * score L y < 0 := by
      have hsq : 0 < r * r := mul_self_pos.mpr h₂
      have he : (r * r) * (score L x * score L y) =
          (r * score L x) * (r * score L y) := by ring
      exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg hsq.le h)) (he.symm ▸ hh)
    obtain ⟨t, ht⟩ := path_hits_wall_of_score_product_neg L P hprod
    exact (hoff t ht).elim
  · exact hy

/-- A path that enters a strict half-plane across its boundary meets the wall. -/
theorem wall_contact_of_entering (L : GeodesicLine) (r : ℝ) {x y : ℍ} (P : Path x y)
    (hx : r * score L x ≤ 0) (hy : 0 < r * score L y) :
    ∃ t : unitInterval, P t ∈ L.carrier := by
  have hr : r ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, r * score L (P t) = 0 := by
    apply intermediate_value_univ (0 : unitInterval) (1 : unitInterval)
      (continuous_const.mul ((score_continuous L).comp P.continuous))
    change 0 ∈ Icc (r * score L (P 0)) (r * score L (P 1))
    rw [P.source, P.target]
    exact ⟨hx, hy.le⟩
  exact ⟨t, (score_zero_iff L _).mp ((mul_eq_zero.mp ht).resolve_left hr)⟩

/-- When two disjoint lifted cuffs have a point on the opposite side of
both, their two selected open half-planes are nested if they overlap. -/
theorem nested_halfPlanes_of_overlap (L M : GeodesicLine) {u w v x : ℍ}
    (hwall : Disjoint L.carrier M.carrier)
    (hvL : score L u * score L v < 0) (hvM : score M w * score M v < 0)
    (hxL : x ∈ halfPlane L u) (hxM : x ∈ halfPlane M w) :
    halfPlane L u ⊆ halfPlane M w ∨ halfPlane M w ⊆ halfPlane L u := by
  obtain ⟨f, hf, _, hM, _⟩ := geodesicLine_parametrization M
  have hMconn : IsPreconnected M.carrier := hM ▸ isPreconnected_range hf.continuous
  have hu : score L u ≠ 0 := by
    intro he
    rw [he, zero_mul] at hvL
    exact (lt_irrefl 0) hvL
  have hscore : Continuous (fun y => score L u * score L y) :=
    continuous_const.mul (score_continuous L)
  have hne (y : ℍ) (hy : y ∈ M.carrier) : score L u * score L y ≠ 0 :=
    mul_ne_zero hu (fun hz => disjoint_left.mp hwall ((score_zero_iff L _).mp hz) hy)
  rcases hMconn.mapsTo_Ioi_or_Iio hscore.continuousOn hne with hpos | hneg
  · right
    intro y hy
    change 0 < score L u * score L y
    by_contra! h
    have hprod : score M v * score M y < 0 := by
      have he : 0 < score M w * score M y := hy
      have hn := mul_neg_of_neg_of_pos hvM he
      have hr : 0 ≤ score M w * score M w := mul_self_nonneg _
      have heq : (score M w * score M w) * (score M v * score M y) =
          (score M w * score M v) * (score M w * score M y) := by ring
      exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg hr h)) (heq.symm ▸ hn)
    obtain ⟨t, ht⟩ := path_hits_wall_of_score_product_neg M (chord v y) hprod
    have hnonpos : score L u * score L (chord v y t) ≤ 0 := by
      rw [oriented_score_chord]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) hvL.le)
        (mul_nonpos_of_nonneg_of_nonpos t.property.1 h)
    exact (not_lt_of_ge hnonpos) (hpos ht)
  · left
    intro y hy
    apply pos_score_of_path M (score M w) (chord x y) hxM
    intro t ht
    exact (not_lt_of_ge (show score L u * score L (chord x y t) ≤ 0 from (hneg ht).le))
      (chord_in_halfPlane L u hxL hy t)

end Bolza.PeakTraceLemmasCuffHalfPlanes

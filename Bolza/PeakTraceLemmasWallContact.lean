/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTraceLemmasWallFamily
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTraceLemmasWallContact

open Set ThinPartNativeHalfspaces
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open Bolza.PeakTraceLemmasWallFamily
open scoped UpperHalfPlane

/-- The signed affine wall coordinate on the native cover. -/
def score (L : GeodesicLine) (z : ℍ) : ℝ := affineScore L (coordinates z)

theorem score_zero_iff (L : GeodesicLine) (z : ℍ) :
    score L z = 0 ↔ z ∈ L.carrier := (carrier_iff_equation L z).symm

theorem score_continuous (L : GeodesicLine) : Continuous (score L) := by
  unfold score affineScore
  exact (((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).sub continuous_const).comp coordinates_continuous

theorem score_pathPoint (L : GeodesicLine) (u v : ℍ) (t : unitInterval) :
    score L (pathPoint u v t) = (1 - (t : ℝ)) * score L u + (t : ℝ) * score L v := by
  unfold score
  rw [coordinates_pathPoint, score_affine_two]

private theorem zero_between_of_path {u v : ℍ} (L : GeodesicLine) (P : Path u v)
    (ha : score L u ≤ 0) (hb : 0 ≤ score L v) :
    ∃ t : unitInterval, score L (P t) = 0 := by
  apply intermediate_value_univ (0 : unitInterval) (1 : unitInterval)
    ((score_continuous L).comp P.continuous)
  change 0 ∈ Icc (score L (P 0)) (score L (P 1))
  rw [P.source, P.target]
  exact ⟨ha, hb⟩

/-- A path with opposite strict wall signs must meet that wall. -/
theorem path_hits_wall_of_score_product_neg {u v : ℍ} (L : GeodesicLine) (P : Path u v)
    (h : score L u * score L v < 0) : ∃ t : unitInterval, P t ∈ L.carrier := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · obtain ⟨s, hs⟩ := zero_between_of_path L P.symm hv.le hu.le
    exact ⟨unitInterval.symm s, (score_zero_iff L _).mp hs⟩
  · obtain ⟨s, hs⟩ := zero_between_of_path L P hu.le hv.le
    exact ⟨s, (score_zero_iff L _).mp hs⟩

theorem path_hits_wall_of_chord_hit {u v : ℍ} (L : GeodesicLine) (P : Path u v)
    (hu : u ∉ L.carrier) (hv : v ∉ L.carrier)
    {t : unitInterval} (ht : pathPoint u v t ∈ L.carrier) :
    ∃ s : unitInterval, P s ∈ L.carrier := by
  have hzero := (score_zero_iff L _).mpr ht
  rw [score_pathPoint] at hzero
  have hcoef : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hpos : ¬ (0 < score L u ∧ 0 < score L v) := by
    rintro ⟨ha, hb⟩
    have hmin := lt_min ha hb
    have hx := mul_le_mul_of_nonneg_left (min_le_left (score L u) (score L v)) hcoef
    have hy := mul_le_mul_of_nonneg_left (min_le_right (score L u) (score L v)) t.property.1
    nlinarith only [hmin, hx, hy, hzero]
  have hneg : ¬ (score L u < 0 ∧ score L v < 0) := by
    rintro ⟨ha, hb⟩
    have hmax := max_lt ha hb
    have hx := mul_le_mul_of_nonneg_left (le_max_left (score L u) (score L v)) hcoef
    have hy := mul_le_mul_of_nonneg_left (le_max_right (score L u) (score L v)) t.property.1
    nlinarith only [hmax, hx, hy, hzero]
  by_cases ha : score L u ≤ 0
  · have hb : 0 ≤ score L v := le_of_not_gt fun hn =>
      hneg ⟨lt_of_le_of_ne ha (fun he => hu ((score_zero_iff L u).mp he)), hn⟩
    obtain ⟨s, hs⟩ := zero_between_of_path L P ha hb
    exact ⟨s, (score_zero_iff L _).mp hs⟩
  · have hb : score L v ≤ 0 := le_of_not_gt fun hn => hpos ⟨lt_of_not_ge ha, hn⟩
    obtain ⟨s, hs⟩ := zero_between_of_path L P.symm hb (lt_of_not_ge ha).le
    exact ⟨unitInterval.symm s, (score_zero_iff L _).mp hs⟩

/-- A single lifted wall contact of a path bounds the contact count of
the straight chord with the entire disjoint wall family. -/
theorem chord_inter_subsingleton {T : Set ℍ} (W : WallFamily T) (hW : DisjointWalls W)
    {u v : ℍ} (P : Path u v) (hu : u ∉ T) (hv : v ∉ T)
    (hP : (range P ∩ T).Subsingleton) : (range (pathPoint u v) ∩ T).Subsingleton := by
  rintro _ ⟨⟨s, rfl⟩, hs⟩ _ ⟨⟨t, rfl⟩, ht⟩
  obtain ⟨i, hi⟩ := (W.mem_iff _).mp hs
  obtain ⟨j, hj⟩ := (W.mem_iff _).mp ht
  have hit (k : W.Index) {r : unitInterval} (hr : pathPoint u v r ∈ (W.line k).carrier) :
      ∃ a : unitInterval, P a ∈ (W.line k).carrier :=
    path_hits_wall_of_chord_hit (W.line k) P
      (fun hu' => hu ((W.mem_iff _).mpr ⟨k, hu'⟩))
      (fun hv' => hv ((W.mem_iff _).mpr ⟨k, hv'⟩)) hr
  obtain ⟨a, ha⟩ := hit i hi
  obtain ⟨b, hb⟩ := hit j hj
  have hab : P a = P b :=
    hP ⟨mem_range_self _, (W.mem_iff _).mpr ⟨i, ha⟩⟩
      ⟨mem_range_self _, (W.mem_iff _).mpr ⟨j, hb⟩⟩
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (hW hn) ha (hab.symm ▸ hb)
  subst j
  have h₁ := (score_zero_iff _ _).mpr hi
  have h₂ := (score_zero_iff _ _).mpr hj
  rw [score_pathPoint] at h₁ h₂
  have hne : score (W.line i) u ≠ score (W.line i) v := by
    intro he
    have hzero : score (W.line i) u = 0 := by rw [← he] at h₁; nlinarith only [h₁]
    exact hu ((W.mem_iff u).mpr ⟨i, (score_zero_iff _ _).mp hzero⟩)
  have hprod : ((s : ℝ) - (t : ℝ)) * (score (W.line i) u - score (W.line i) v) = 0 :=
    by nlinarith only [h₁, h₂]
  exact congrArg (pathPoint u v) (Subtype.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne))))

end Bolza.PeakTraceLemmasWallContact

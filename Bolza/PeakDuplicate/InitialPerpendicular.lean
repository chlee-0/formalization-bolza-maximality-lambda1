/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HyperbolicPolygons.Perpendicular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false

namespace Bolza.PeakDuplicate.InitialPerpendicular

open Set Real Bolza.HyperbolicPolygons.Coordinates Bolza.HyperbolicPolygons.Lines
open Bolza.HyperbolicPolygons.Perpendicular
open scoped UpperHalfPlane

private theorem footVector_timelike (L : GeodesicLine) (p : ℍ) :
    form (footVector L.outward (coord p)) (footVector L.outward (coord p)) =
      -(form L.outward (coord p) ^ 2 + 1) := by
  simp only [footVector, form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    form_comm (coord p) L.outward, L.unit, form_coord_self]
  ring

/-- Develop the perpendicular through a prescribed point and its foot
on the axis. The foot is the normalized time-like projection of the
point, so its construction works at either rim lift. -/
theorem perpendicular_through_point (L : GeodesicLine) (p : ℍ) :
    ∃ (R : GeodesicLine) (q : ℍ), p ∈ R.carrier ∧ q ∈ R.carrier ∧
      q ∈ L.carrier ∧ R.Perpendicular L := by
  let n := L.outward
  let v := footVector n (coord p)
  let u := normal (coord p) n
  let d := sqrt (form n (coord p) ^ 2 + 1)
  have hp : 0 < form n (coord p) ^ 2 + 1 := by positivity
  have hd : 0 < d := sqrt_pos.mpr hp
  have hd₂ : d ^ 2 = form n (coord p) ^ 2 + 1 := sq_sqrt hp.le
  have hu : form u u = d ^ 2 := by
    change form (normal (coord p) n) (normal (coord p) n) = d ^ 2
    rw [form_normal_normal, form_comm (coord p) n, form_coord_self, hd₂]
    have hn : form n n = 1 := L.unit
    rw [hn]
    ring
  let R : GeodesicLine := ⟨d⁻¹ • u, by
    rw [form_smul_left, form_smul_right, hu]
    field_simp [hd.ne'] <;> ring⟩
  have hR₀ : form (coord p) R.outward = 0 := by
    change form (coord p) (d⁻¹ • normal (coord p) n) = 0
    rw [form_smul_right, form_comm (coord p), form_normal_left, mul_zero]
  have hR₁ : R.Perpendicular L := by
    change form (d⁻¹ • normal (coord p) n) n = 0
    rw [form_smul_left, form_normal_right, mul_zero]
  have hv : form v v = -(d ^ 2) := (footVector_timelike L p).trans (congrArg Neg.neg hd₂.symm)
  have hvneg : form v v < 0 := by
    rw [hv]
    exact neg_lt_zero.mpr (sq_pos_of_pos hd)
  let w := (futureSign v / d) • v
  have hw : form w w = -1 := by
    change form ((futureSign v / d) • v) ((futureSign v / d) • v) = -1
    rw [form_smul_left, form_smul_right, hv, ← mul_assoc, ← pow_two,
      div_pow, futureSign_sq, mul_neg, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
  have htime : 0 < w.2.2 := by
    change 0 < (futureSign v / d) * v.2.2
    rw [div_mul_eq_mul_div]
    exact div_pos (futureSign_pos hvneg) hd
  let q := point w hw htime
  have hq : coord q = w := coord_point _ _ _
  have hn : form v n = 0 := form_foot n (coord p) L.unit
  have hvr : form v R.outward = 0 := by
    change form (footVector n (coord p)) R.outward = 0
    have hnr : form n R.outward = 0 := (form_comm _ _).trans hR₁
    rw [footVector, form_sub_left, form_smul_left, hR₀, hnr, mul_zero, sub_zero]
  refine ⟨R, q, hR₀, ?_, ?_, hR₁⟩
  · change form (coord q) R.outward = 0
    rw [hq]
    change form ((futureSign v / d) • v) R.outward = 0
    rw [form_smul_left, hvr, mul_zero]
  · change form (coord q) n = 0
    rw [hq]
    change form ((futureSign v / d) • v) n = 0
    rw [form_smul_left, hn, mul_zero]

/-- The two initial perpendicular lines can be placed at the same
endpoint lifts used by the annulus, with real arclength feet. -/
theorem perpendiculars_at_annular_endpoints
    (L : GeodesicLine) (A : ℝ → ℍ) (hA : range A = L.carrier) (p q : ℍ) :
    ∃ (P Q : GeodesicLine) (s t : ℝ), P.Perpendicular L ∧ Q.Perpendicular L ∧
      p ∈ P.carrier ∧ q ∈ Q.carrier ∧ A s ∈ P.carrier ∧ A t ∈ Q.carrier := by
  obtain ⟨P, u, hp, hu, huL, hP⟩ := perpendicular_through_point L p
  obtain ⟨Q, v, hq, hv, hvL, hQ⟩ := perpendicular_through_point L q
  obtain ⟨s, hs⟩ : u ∈ range A := hA.symm ▸ huL
  obtain ⟨t, ht⟩ : v ∈ range A := hA.symm ▸ hvL
  exact ⟨P, Q, s, t, hP, hQ, hp, hq, by rwa [hs], by rwa [ht]⟩

end Bolza.PeakDuplicate.InitialPerpendicular

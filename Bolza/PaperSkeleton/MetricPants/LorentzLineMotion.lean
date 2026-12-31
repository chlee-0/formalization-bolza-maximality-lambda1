/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Perpendicular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LorentzLineMotion

open Set Real HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPolygons.Perpendicular
open scoped UpperHalfPlane

private theorem sinhone_ne : sinh (1 : ℝ) ≠ 0 := (sinh_pos_iff.mpr zero_lt_one).ne'

private def unitLine (p q : ℍ) (hd : dist p q = 1) : GeodesicLine where
  outward := (sinh 1)⁻¹ • normal (coord p) (coord q)
  unit := by
    rw [form_smul_left, form_smul_right, form_normal_normal, form_coord_self, form_coord_self,
      form_coord, form_coord, dist_comm q p, hd]
    have he : cosh (1 : ℝ) ^ 2 - 1 = sinh 1 ^ 2 := by
      linarith only [cosh_sq_sub_sinh_sq (1 : ℝ)]
    have h : -cosh (1 : ℝ) * -cosh 1 - (-1) * (-1) = sinh 1 ^ 2 := by
      nlinarith only [he]
    rw [h]
    field_simp [sinhone_ne] <;> ring

private theorem anchor_tangent {p q : ℍ} (hd : dist p q = 1) :
    let T := (sinh 1)⁻¹ • (coord q - cosh 1 • coord p)
    form T T = 1 ∧ form (coord p) T = 0 := by
  dsimp only
  have hc : form (coord p) (coord q) = -cosh 1 := by rw [form_coord, hd]
  have hc' := (form_comm (coord q) (coord p)).trans hc
  constructor
  · simp only [form_smul_left, form_smul_right, form_sub_left, form_sub_right, form_coord_self,
      hc, hc']
    field_simp [sinhone_ne] <;> nlinarith only [cosh_sq_sub_sinh_sq (1 : ℝ)]
  · simp only [form_smul_right, form_sub_right, form_coord_self, hc]
    ring

private theorem normal_multiple (L : GeodesicLine) {p q : ℍ} (hd : dist p q = 1)
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    ∃ k : ℝ, k ≠ 0 ∧ (unitLine p q hd).outward = k • L.outward := by
  let T := (sinh 1)⁻¹ • (coord q - cosh 1 • coord p)
  let N := unitLine p q hd
  have htL : form T L.outward = 0 := by
    have hp' : form (coord p) L.outward = 0 := hp
    have hq' : form (coord q) L.outward = 0 := hq
    simp [T, hp', hq']
  have hN₀ : form (coord p) N.outward = 0 := by
    change form (coord p) ((sinh 1)⁻¹ • normal (coord p) (coord q)) = 0
    rw [form_smul_right, form_comm (coord p), form_normal_left, mul_zero]
  have hN₁ : form (coord q) N.outward = 0 := by
    change form (coord q) ((sinh 1)⁻¹ • normal (coord p) (coord q)) = 0
    rw [form_smul_right, form_comm (coord q), form_normal_right, mul_zero]
  have htN : form T N.outward = 0 := by simp [T, hN₀, hN₁]
  have ht := anchor_tangent hd
  have he := frame_expansion (coord p) T L.outward N.outward
    (form_coord_self p) ht.1 L.unit ht.2 hp htL
  simp only [hN₀, htN, neg_zero, zero_smul, add_zero, zero_add] at he
  refine ⟨form L.outward N.outward, ?_, he⟩
  intro hz
  have hN : N.outward = 0 := he.trans (by rw [hz, zero_smul])
  have hn := N.unit
  rw [hN] at hn
  norm_num [form] at hn

private theorem pairing_normal_sq (u v w : Vec) :
    form w (normal u v) ^ 2 =
      form u u * form v w ^ 2 + form v v * form u w ^ 2 + form w w * form u v ^ 2 -
        form u u * form v v * form w w - 2 * form u v * form v w * form u w := by
  unfold normal form
  dsimp only
  ring

private theorem unitLine_image (e : ℍ ≃ᵢ ℍ) (p q z : ℍ) (hd : dist p q = 1) :
    e z ∈ (unitLine (e p) (e q) ((e.dist_eq p q).trans hd)).carrier ↔
      z ∈ (unitLine p q hd).carrier := by
  have hs : form (coord (e z)) (normal (coord (e p)) (coord (e q))) ^ 2 =
      form (coord z) (normal (coord p) (coord q)) ^ 2 := by
    simp only [pairing_normal_sq, form_coord, e.dist_eq]
  have hpow : (2 : ℕ) ≠ 0 := by norm_num
  change (form (coord (e z)) ((sinh 1)⁻¹ • normal (coord (e p)) (coord (e q))) = 0) ↔
    form (coord z) ((sinh 1)⁻¹ • normal (coord p) (coord q)) = 0
  simp only [form_smul_right, mul_eq_zero, inv_ne_zero sinhone_ne, false_or]
  constructor
  · intro h
    apply (pow_eq_zero_iff hpow).mp
    rw [← hs, h, zero_pow hpow]
  · intro h
    apply (pow_eq_zero_iff hpow).mp
    rw [hs, h, zero_pow hpow]

private theorem anchors_exist (L : GeodesicLine) : ∃ p ∈ L.carrier, ∃ q ∈ L.carrier, dist p q = 1 := by
  obtain ⟨f, hf, _, hL, _⟩ := geodesicLine_parametrization L
  refine ⟨f 0, hL ▸ mem_range_self 0, f 1, hL ▸ mem_range_self 1, ?_⟩
  rw [hf.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one]

private def anchors (L : GeodesicLine) : ℍ × ℍ :=
  ⟨(anchors_exist L).choose, (anchors_exist L).choose_spec.2.choose⟩

private theorem anchors_spec (L : GeodesicLine) :
    (anchors L).1 ∈ L.carrier ∧ (anchors L).2 ∈ L.carrier ∧ dist (anchors L).1 (anchors L).2 = 1 :=
  ⟨(anchors_exist L).choose_spec.1, (anchors_exist L).choose_spec.2.choose_spec⟩

@[no_expose] def transportLine (e : ℍ ≃ᵢ ℍ) (L : GeodesicLine) : GeodesicLine :=
  unitLine (e (anchors L).1) (e (anchors L).2) ((e.dist_eq _ _).trans (anchors_spec L).2.2)

theorem transportLine_carrier (e : ℍ ≃ᵢ ℍ) (L : GeodesicLine) :
    (transportLine e L).carrier = e '' L.carrier := by
  obtain ⟨hp, hq, hd⟩ := anchors_spec L
  obtain ⟨k, hk, he⟩ := normal_multiple L hd hp hq
  ext z
  let u := e.symm z
  have hu : e u = z := e.apply_symm_apply z
  rw [← hu]
  have htest : e u ∈ (transportLine e L).carrier ↔ u ∈ L.carrier := by
    unfold transportLine
    rw [unitLine_image]
    change form (coord u) (unitLine (anchors L).1 (anchors L).2 hd).outward = 0 ↔
      form (coord u) L.outward = 0
    rw [he, form_smul_right, mul_eq_zero, or_iff_right hk]
  rw [htest]
  exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, hv, huv⟩ => e.injective huv ▸ hv⟩

theorem transportLine_perpendicular (e : ℍ ≃ᵢ ℍ) (L M : GeodesicLine) :
    (transportLine e L).Perpendicular (transportLine e M) ↔ L.Perpendicular M := by
  obtain ⟨hp, hq, hd⟩ := anchors_spec L
  obtain ⟨hr, hs, hd'⟩ := anchors_spec M
  obtain ⟨k, hk, he⟩ := normal_multiple L hd hp hq
  obtain ⟨j, hj, he'⟩ := normal_multiple M hd' hr hs
  have hform : form (transportLine e L).outward (transportLine e M).outward =
      form (unitLine (anchors L).1 (anchors L).2 hd).outward
        (unitLine (anchors M).1 (anchors M).2 hd').outward := by
    unfold transportLine unitLine
    simp only [form_smul_left, form_smul_right, form_normal_normal, form_coord, e.dist_eq]
  change _ = 0 ↔ form L.outward M.outward = 0
  rw [hform, he, he', form_smul_left, form_smul_right]
  simp only [mul_eq_zero, hk, hj, false_or]

theorem perpendicular_of_same_carrier (L M P : GeodesicLine) (h : L.carrier = M.carrier)
    (hP : P.Perpendicular M) : P.Perpendicular L := by
  obtain ⟨p, hp, q, hq, hd⟩ := anchors_exist L
  obtain ⟨k, hk, hL⟩ := normal_multiple L hd hp hq
  obtain ⟨j, _, hM⟩ := normal_multiple M hd (h ▸ hp) (h ▸ hq)
  have he : form P.outward ((unitLine p q hd).outward) = 0 := by
    rw [hM, form_smul_right, show form P.outward M.outward = 0 from hP, mul_zero]
  rw [hL, form_smul_right] at he
  exact (mul_eq_zero.mp he).resolve_left hk

/-- Perpendiculars to a shared geodesic that meet have the same carrier. -/
theorem perpendiculars_eq_of_intersection (L P Q : GeodesicLine)
    (hPL : P.Perpendicular L) (hQL : Q.Perpendicular L) {x y : ℍ}
    (hxL : x ∈ L.carrier) (hxP : x ∈ P.carrier) (hyP : y ∈ P.carrier) (hyQ : y ∈ Q.carrier) :
    P.carrier = Q.carrier := by
  have hLP : form L.outward P.outward = 0 := (form_comm _ _).trans hPL
  have hy := frame_expansion (coord x) L.outward P.outward (coord y)
    (form_coord_self x) L.unit P.unit hxL hxP hLP
  have hyP' : form P.outward (coord y) = 0 := (form_comm _ _).trans hyP
  rw [hyP', zero_smul, add_zero] at hy
  have hv : form (coord y) Q.outward = 0 := hyQ
  have hLQ : form L.outward Q.outward = 0 := (form_comm _ _).trans hQL
  have he := congrArg (fun v => form v Q.outward) hy
  rw [hv, form_add_left, form_smul_left, form_smul_left, hLQ, mul_zero, add_zero,
    form_coord, neg_neg] at he
  have hxQ := (mul_eq_zero.mp he.symm).resolve_left (cosh_pos _).ne'
  have hQ := frame_expansion (coord x) L.outward P.outward Q.outward
    (form_coord_self x) L.unit P.unit hxL hxP hLP
  simp only [hxQ, hLQ, neg_zero, zero_smul, add_zero, zero_add] at hQ
  have hk : form P.outward Q.outward ≠ 0 := by
    intro hz
    have hzero : Q.outward = 0 := hQ.trans (by rw [hz, zero_smul])
    have hu := Q.unit
    rw [hzero] at hu
    norm_num [form] at hu
  ext z
  change form (coord z) P.outward = 0 ↔ form (coord z) Q.outward = 0
  rw [hQ, form_smul_right, mul_eq_zero, or_iff_right hk]

end Bolza.PaperSkeleton.MetricPants.LorentzLineMotion

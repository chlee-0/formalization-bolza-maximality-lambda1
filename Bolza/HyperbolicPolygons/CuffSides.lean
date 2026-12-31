/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Perpendicular

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.CuffSides
open scoped UpperHalfPlane
open Coordinates Lines Perpendicular Real

theorem ultraparallel_of_form_lt {L M : GeodesicLine}
    (h : form L.outward M.outward < -1) : Ultraparallel L M := by
  unfold Ultraparallel
  rw [abs_of_neg (by linarith : form L.outward M.outward < 0)]
  linarith

/-- Data for a pair of the three outward seam normals in the chosen coordinates. -/
structure SeamPair (L M : GeodesicLine) : Prop where
  separated : form L.outward M.outward < -1
  time_left : 0 ≤ L.outward.2.2
  time_right : 0 ≤ M.outward.2.2
  time_sum : 0 < L.outward.2.2 + M.outward.2.2

theorem SeamPair.symm {L M : GeodesicLine} (h : SeamPair L M) : SeamPair M L :=
  ⟨(form_comm _ _).trans_lt h.separated, h.time_right, h.time_left,
    by simpa only [add_comm] using h.time_sum⟩

def SeamPair.start {L M : GeodesicLine} (h : SeamPair L M) : ℍ :=
  foot L M (ultraparallel_of_form_lt h.separated)

theorem SeamPair.start_mem {L M : GeodesicLine} (h : SeamPair L M) :
    h.start ∈ L.carrier :=
  foot_mem L M (ultraparallel_of_form_lt h.separated)

theorem SeamPair.scale_pos {L M : GeodesicLine} (h : SeamPair L M) :
    0 < scaleNormal L.outward M.outward :=
  scaleNormal_pos (ultraparallel_of_form_lt h.separated)

theorem SeamPair.foot_time_pos {L M : GeodesicLine} (h : SeamPair L M) :
    0 < (footVector L.outward M.outward).2.2 := by
  change 0 < M.outward.2.2 - form L.outward M.outward * L.outward.2.2
  have hl : 0 ≤ (-1 - form L.outward M.outward) * L.outward.2.2 :=
    mul_nonneg (sub_nonneg.mpr h.separated.le) h.time_left
  nlinarith only [hl, h.time_sum]

theorem SeamPair.form_start {L M : GeodesicLine} (h : SeamPair L M) (v : Vec) :
    form (coord h.start) v =
      (form M.outward v - form L.outward M.outward * form L.outward v) /
        scaleNormal L.outward M.outward := by
  unfold SeamPair.start
  rw [coord_foot, futureSign, if_pos h.foot_time_pos]
  simp only [footVector, form_smul_left, form_sub_left, one_div, inv_mul_eq_div]

theorem SeamPair.start_opposite {L M : GeodesicLine} (h : SeamPair L M) :
    form (coord h.start) M.outward < 0 := by
  rw [h.form_start, M.unit, ← pow_two (form L.outward M.outward),
    ← neg_sub (form L.outward M.outward ^ 2) 1,
    ← scaleNormal_sq (ultraparallel_of_form_lt h.separated)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos h.scale_pos)) h.scale_pos

theorem SeamPair.start_inner {L M : GeodesicLine} (h : SeamPair L M) (v : Vec)
    (hL : form L.outward v ≤ 0) (hM : form M.outward v ≤ 0)
    (hstrict : form L.outward v < 0 ∨ form M.outward v < 0) :
    form (coord h.start) v < 0 := by
  rw [h.form_start]
  apply div_neg_of_neg_of_pos _ h.scale_pos
  have hk : form L.outward M.outward < 0 := h.separated.trans (by norm_num)
  rcases hstrict with hl | hm
  · exact sub_neg.mpr (hM.trans_lt (mul_pos_of_neg_of_neg hk hl))
  · exact sub_neg.mpr (hm.trans_le (mul_nonneg_of_nonpos_of_nonpos hk.le hL))

theorem SeamPair.start_dist {L M : GeodesicLine} (h : SeamPair L M) :
    cosh (dist h.start h.symm.start) = -form L.outward M.outward := by
  have he := common_perpendicular_cosh L M (ultraparallel_of_form_lt h.separated)
  rw [abs_of_neg (h.separated.trans (by norm_num))] at he
  exact he

theorem triple_normal_sq (n m k : Vec) :
    form (normal n m) k ^ 2 =
      -form n n * form m m * form k k + form n n * form m k ^ 2 +
        form m m * form n k ^ 2 + form k k * form n m ^ 2 -
        2 * form n m * form m k * form n k := by
  dsimp [normal, form]
  ring

theorem form_normal_ne {L M K : GeodesicLine}
    (hLM : SeamPair L M) (hLK : SeamPair L K) (hMK : SeamPair M K) :
    form (normal L.outward M.outward) K.outward ≠ 0 := by
  have h := triple_normal_sq L.outward M.outward K.outward
  rw [L.unit, M.unit, K.unit] at h
  have ha := hLM.separated
  have hb := hLK.separated
  have hc := hMK.separated
  have h₁ : 1 < form L.outward M.outward ^ 2 := by
    nlinarith only [mul_pos (show 0 < -1 - form L.outward M.outward by linarith)
      (show 0 < 1 - form L.outward M.outward by linarith)]
  have h₂ : form L.outward M.outward * form M.outward K.outward * form L.outward K.outward ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
  intro hz
  rw [hz, zero_pow two_ne_zero] at h
  nlinarith only [h, h₁, h₂, sq_nonneg (form L.outward K.outward),
    sq_nonneg (form M.outward K.outward)]

def cuffSign (u k : Vec) : ℝ := if 0 < form u k then -1 else 1

/-- Coorient the common perpendicular so the third seam is on its inner side. -/
def cuffLine {L M : GeodesicLine} (h : SeamPair L M) (K : GeodesicLine) : GeodesicLine where
  outward := cuffSign (normal L.outward M.outward) K.outward •
    (perpendicularLine L M (ultraparallel_of_form_lt h.separated)).outward
  unit := by
    have hu := (perpendicularLine L M (ultraparallel_of_form_lt h.separated)).unit
    rw [form_smul_left, form_smul_right, hu, cuffSign]
    split <;> norm_num

theorem cuffLine_perp {L M : GeodesicLine} (h : SeamPair L M) (K : GeodesicLine) :
    (cuffLine h K).Perpendicular L ∧ (cuffLine h K).Perpendicular M := by
  have he := perpendicularLine_perp L M (ultraparallel_of_form_lt h.separated)
  change form (perpendicularLine L M _).outward L.outward = 0 ∧
    form (perpendicularLine L M _).outward M.outward = 0 at he
  simp only [GeodesicLine.Perpendicular, cuffLine, form_smul_left, he.1, he.2, mul_zero, and_self]

theorem cuffLine_mem {L M : GeodesicLine} (h : SeamPair L M) (K : GeodesicLine) :
    h.start ∈ (cuffLine h K).carrier ∧ h.symm.start ∈ (cuffLine h K).carrier := by
  have he := foot_mem_perpendicularLine L M (ultraparallel_of_form_lt h.separated)
  have hL : form (coord h.start) (perpendicularLine L M _).outward = 0 := he.1
  have hM : form (coord h.symm.start) (perpendicularLine L M _).outward = 0 := he.2
  simp only [GeodesicLine.carrier, Set.mem_setOf_eq, cuffLine, form_smul_right, hL, hM,
    mul_zero, and_self]

theorem cuffLine_third {L M K : GeodesicLine}
    (h : SeamPair L M) (hLK : SeamPair L K) (hMK : SeamPair M K) :
    form K.outward (cuffLine h K).outward < 0 := by
  rw [form_comm K.outward, cuffLine, form_smul_left, perpendicularLine, form_smul_left]
  have hd := inv_pos.mpr h.scale_pos
  have he := form_normal_ne h hLK hMK
  unfold cuffSign
  split_ifs with ht
  · have hh := mul_pos hd ht
    linarith
  · have hh := mul_neg_of_pos_of_neg hd (lt_of_le_of_ne (le_of_not_gt ht) he)
    simpa using hh

theorem cuffLine_other_feet {L M K : GeodesicLine}
    (h : SeamPair L M) (hLK : SeamPair L K) (hMK : SeamPair M K) :
    form (coord hLK.start) (cuffLine h K).outward < 0 ∧
    form (coord hLK.symm.start) (cuffLine h K).outward < 0 ∧
    form (coord hMK.start) (cuffLine h K).outward < 0 ∧
    form (coord hMK.symm.start) (cuffLine h K).outward < 0 := by
  have hL : form L.outward (cuffLine h K).outward = 0 :=
    (form_comm _ _).trans (cuffLine_perp h K).1
  have hM : form M.outward (cuffLine h K).outward = 0 :=
    (form_comm _ _).trans (cuffLine_perp h K).2
  have hK := cuffLine_third h hLK hMK
  exact ⟨hLK.start_inner _ hL.le hK.le (Or.inr hK),
    hLK.symm.start_inner _ hK.le hL.le (Or.inl hK),
    hMK.start_inner _ hM.le hK.le (Or.inr hK),
    hMK.symm.start_inner _ hK.le hM.le (Or.inl hK)⟩

end Bolza.HyperbolicPolygons.CuffSides

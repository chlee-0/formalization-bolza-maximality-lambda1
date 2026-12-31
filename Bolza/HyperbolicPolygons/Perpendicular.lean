/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Lines

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Perpendicular
open scoped UpperHalfPlane
open Coordinates Lines Real

/-- The strict Gram criterion for two ultraparallel unoriented lines. Flipping
either choice of outward normal preserves this predicate. -/
def Ultraparallel (L M : GeodesicLine) : Prop := 1 < |form L.outward M.outward|

def footVector (n m : Vec) : Vec := m - form n m • n

def scaleNormal (n m : Vec) : ℝ := sqrt (form n m ^ 2 - 1)

theorem scaleNormal_pos {n m : Vec} (h : 1 < |form n m|) :
    0 < scaleNormal n m := by
  have hp : 0 < form n m ^ 2 - 1 := by
    rw [← sq_abs]
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < |form n m| + 1 by positivity)]
  exact sqrt_pos.mpr hp

theorem scaleNormal_sq {n m : Vec} (h : 1 < |form n m|) :
    scaleNormal n m ^ 2 = form n m ^ 2 - 1 := by
  apply sq_sqrt
  exact sub_nonneg.mpr (by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ |form n m| + 1 by positivity)])

theorem scaleNormal_comm (n m : Vec) : scaleNormal n m = scaleNormal m n := by
  rw [scaleNormal, form_comm n m, scaleNormal]

@[simp] theorem form_foot (n m : Vec) (hn : form n n = 1) :
    form (footVector n m) n = 0 := by
  simp [footVector, hn, form_comm m n]

theorem form_foot_sq (n m : Vec) (hn : form n n = 1) (hm : form m m = 1) :
    form (footVector n m) (footVector n m) = 1 - form n m ^ 2 := by
  simp only [footVector, form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    form_comm m n, hn, hm]
  ring

theorem form_foot_swap (n m : Vec) (hn : form n n = 1) (hm : form m m = 1) :
    form (footVector n m) (footVector m n) = form n m * (form n m ^ 2 - 1) := by
  simp only [footVector, form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    form_comm m n, hn, hm]
  ring

/-- Choosing a sign puts the time-like vector on the upper branch. -/
def futureSign (v : Vec) : ℝ := if 0 < v.2.2 then 1 else -1

theorem futureSign_sq (v : Vec) : futureSign v ^ 2 = 1 := by
  unfold futureSign
  split <;> norm_num

theorem futureSign_pos {v : Vec} (h : form v v < 0) : 0 < futureSign v * v.2.2 := by
  unfold futureSign
  split_ifs with ht
  · simpa using ht
  · have hne : v.2.2 ≠ 0 := by
      intro hz
      simp [form, hz] at h
      nlinarith only [h, sq_nonneg v.1, sq_nonneg v.2.1]
    have hneg := lt_of_le_of_ne (le_of_not_gt ht) hne
    linarith

def foot (L M : GeodesicLine) (h : Ultraparallel L M) : ℍ := by
  let n := L.outward
  let m := M.outward
  let v := footVector n m
  let d := scaleNormal n m
  have hd := scaleNormal_pos h
  have hd' := scaleNormal_sq h
  have hv := form_foot_sq n m L.unit M.unit
  have hneg : form v v < 0 := by
    change form (footVector n m) (footVector n m) < 0
    rw [hv, ← neg_sub, ← hd']
    exact neg_lt_zero.mpr (sq_pos_of_pos hd)
  refine point ((futureSign v / d) • v) ?_ ?_
  · simp only [form_smul_left, form_smul_right]
    change futureSign v / d * (futureSign v / d * form v v) = -1
    have hv' : form v v = -(d ^ 2) := by
      dsimp [v, d]
      rw [hv, hd']
      ring
    have hd₂ : d ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hd)
    rw [hv', ← mul_assoc, ← pow_two, div_pow, futureSign_sq, mul_neg,
      div_mul_cancel₀ _ hd₂]
  · change 0 < (futureSign v / d) * v.2.2
    rw [div_mul_eq_mul_div]
    exact div_pos (futureSign_pos hneg) hd

theorem coord_foot (L M : GeodesicLine) (h : Ultraparallel L M) :
    coord (foot L M h) =
      (futureSign (footVector L.outward M.outward) / scaleNormal L.outward M.outward) •
        footVector L.outward M.outward := by
  unfold foot
  exact coord_point _ _ _

theorem foot_mem (L M : GeodesicLine) (h : Ultraparallel L M) :
    foot L M h ∈ L.carrier := by
  change form (coord (foot L M h)) L.outward = 0
  rw [coord_foot, form_smul_left, form_foot _ _ L.unit, mul_zero]

theorem ultraparallel_symm {L M : GeodesicLine} (h : Ultraparallel L M) :
    Ultraparallel M L := by
  simpa only [Ultraparallel, form_comm M.outward L.outward] using h

def perpendicularLine (L M : GeodesicLine) (h : Ultraparallel L M) : GeodesicLine where
  outward := (scaleNormal L.outward M.outward)⁻¹ • normal L.outward M.outward
  unit := by
    simp only [form_smul_left, form_smul_right, form_normal_normal, L.unit, M.unit, mul_one,
      form_comm M.outward L.outward]
    rw [← pow_two, ← scaleNormal_sq h]
    field_simp [ne_of_gt (scaleNormal_pos h)]
    <;> ring

theorem perpendicularLine_perp (L M : GeodesicLine) (h : Ultraparallel L M) :
    (perpendicularLine L M h).Perpendicular L ∧ (perpendicularLine L M h).Perpendicular M := by
  simp [GeodesicLine.Perpendicular, perpendicularLine]

theorem foot_mem_perpendicularLine (L M : GeodesicLine) (h : Ultraparallel L M) :
    foot L M h ∈ (perpendicularLine L M h).carrier ∧
      foot M L (ultraparallel_symm h) ∈ (perpendicularLine L M h).carrier := by
  change form (coord (foot L M h)) (perpendicularLine L M h).outward = 0 ∧
    form (coord (foot M L (ultraparallel_symm h))) (perpendicularLine L M h).outward = 0
  rw [form_comm (coord (foot L M h)), form_comm (coord (foot M L (ultraparallel_symm h)))]
  simp only [coord_foot, perpendicularLine, footVector, form_smul_left, form_smul_right,
    form_sub_right, form_normal_left, form_normal_right, mul_zero, sub_self, and_self]

/-- The cosh of the native distance between the two actual feet is the absolute
value of the Lorentz Gram pairing of the lines' unit normals. -/
theorem common_perpendicular_cosh (L M : GeodesicLine) (h : Ultraparallel L M) :
    cosh (dist (foot L M h) (foot M L (ultraparallel_symm h))) =
      |form L.outward M.outward| := by
  let n := L.outward
  let m := M.outward
  let k := form n m
  let d := scaleNormal n m
  let s := futureSign (footVector n m)
  let t := futureSign (footVector m n)
  have hd : d ≠ 0 := ne_of_gt (scaleNormal_pos h)
  have he := form_coord (foot L M h) (foot M L (ultraparallel_symm h))
  rw [coord_foot, coord_foot, form_smul_left, form_smul_right, scaleNormal_comm m n,
    form_foot_swap _ _ L.unit M.unit] at he
  change s / d * (t / d * (k * (k ^ 2 - 1))) =
    -cosh (dist (foot L M h) (foot M L (ultraparallel_symm h))) at he
  rw [← scaleNormal_sq h] at he
  have ht : s * t * k = -cosh (dist (foot L M h) (foot M L (ultraparallel_symm h))) := by
    calc
      _ = s / d * (t / d * (k * d ^ 2)) := by field_simp [hd] <;> ring
      _ = _ := he
  have hsabs : |s| = 1 := by dsimp [s, futureSign]; split <;> norm_num
  have htabs : |t| = 1 := by dsimp [t, futureSign]; split <;> norm_num
  have ha := congrArg abs ht
  simpa only [abs_mul, hsabs, htabs, one_mul, abs_neg, abs_of_pos (cosh_pos _)] using ha.symm

theorem exists_commonPerpendicular (L M : GeodesicLine) (h : Ultraparallel L M) :
    ∃ (P : GeodesicLine) (p q : ℍ), p ∈ L.carrier ∧ q ∈ M.carrier ∧
      p ∈ P.carrier ∧ q ∈ P.carrier ∧ P.Perpendicular L ∧ P.Perpendicular M ∧
      p ≠ q ∧ cosh (dist p q) = |form L.outward M.outward| := by
  have ha := common_perpendicular_cosh L M h
  refine ⟨perpendicularLine L M h, foot L M h, foot M L (ultraparallel_symm h),
    foot_mem L M h, foot_mem M L (ultraparallel_symm h),
    (foot_mem_perpendicularLine L M h).1, (foot_mem_perpendicularLine L M h).2,
    (perpendicularLine_perp L M h).1, (perpendicularLine_perp L M h).2, ?_, ha⟩
  intro he
  rw [he, dist_self, cosh_zero] at ha
  exact (ne_of_gt h) ha.symm

/-- A perpendicular to both lines is the same complete line, regardless of
the choice of its unit normal. -/
theorem commonPerpendicular_unique_line (L M P : GeodesicLine) (h : Ultraparallel L M)
    (hPL : P.Perpendicular L) (hPM : P.Perpendicular M) :
    P.carrier = (perpendicularLine L M h).carrier := by
  let p := foot L M h
  let N := perpendicularLine L M h
  have hpL : form (coord p) L.outward = 0 := foot_mem L M h
  have hpN : form (coord p) N.outward = 0 := (foot_mem_perpendicularLine L M h).1
  have hLN : form L.outward N.outward = 0 := (form_comm _ _).trans (perpendicularLine_perp L M h).1
  have hLP : form L.outward P.outward = 0 := (form_comm _ _).trans hPL
  have hMP : form M.outward P.outward = 0 := (form_comm _ _).trans hPM
  have hpP : form (coord p) P.outward = 0 := by
    change form (coord (foot L M h)) P.outward = 0
    rw [coord_foot, form_smul_left, footVector, form_sub_left, form_smul_left, hLP, hMP]
    ring
  have hP := frame_expansion (coord p) L.outward N.outward P.outward
    (form_coord_self p) L.unit N.unit hpL hpN hLN
  simp only [hpP, hLP, neg_zero, zero_smul, add_zero, zero_add] at hP
  have hn : form N.outward P.outward ≠ 0 := by
    intro he
    have hz := congrArg (fun w => form w P.outward) hP
    rw [P.unit, form_smul_left, he, zero_mul] at hz
    exact one_ne_zero hz
  ext z
  change form (coord z) P.outward = 0 ↔ form (coord z) N.outward = 0
  rw [hP, form_smul_right, mul_eq_zero]
  exact or_iff_right hn

theorem perpendicular_intersection_unique (L P : GeodesicLine) (h : L.Perpendicular P)
    {p q : ℍ} (hpL : p ∈ L.carrier) (hpP : p ∈ P.carrier)
    (hqL : q ∈ L.carrier) (hqP : q ∈ P.carrier) : q = p := by
  have he := frame_expansion (coord p) L.outward P.outward (coord q)
    (form_coord_self p) L.unit P.unit hpL hpP h
  have hqL' : form L.outward (coord q) = 0 := (form_comm _ _).trans hqL
  have hqP' : form P.outward (coord q) = 0 := (form_comm _ _).trans hqP
  simp only [hqL', hqP', form_coord, neg_neg, zero_smul, add_zero] at he
  have hh := congrArg (fun v => form v v) he
  simp only [form_coord_self, form_smul_left, form_smul_right] at hh
  have hs : cosh (dist p q)^2 = (1 : ℝ)^2 := by nlinarith only [hh]
  have hc := (sq_eq_sq₀ (cosh_pos _).le zero_le_one).mp hs
  have hd : dist p q = 0 :=
    cosh_strictMonoOn.injOn dist_nonneg (le_refl _) (hc.trans cosh_zero.symm)
  exact (dist_eq_zero.mp hd).symm

/-- Uniqueness of both of the actual feet of the common perpendicular. -/
theorem commonPerpendicular_unique_feet (L M P : GeodesicLine) (h : Ultraparallel L M)
    {p q : ℍ} (hpL : p ∈ L.carrier) (hqM : q ∈ M.carrier)
    (hpP : p ∈ P.carrier) (hqP : q ∈ P.carrier)
    (hPL : P.Perpendicular L) (hPM : P.Perpendicular M) :
    p = foot L M h ∧ q = foot M L (ultraparallel_symm h) := by
  let N := perpendicularLine L M h
  have hPN : P.carrier = N.carrier := commonPerpendicular_unique_line L M P h hPL hPM
  rw [hPN] at hpP hqP
  have hNL : L.Perpendicular N := (form_comm _ _).trans (perpendicularLine_perp L M h).1
  have hNM : M.Perpendicular N := (form_comm _ _).trans (perpendicularLine_perp L M h).2
  exact ⟨perpendicular_intersection_unique L N hNL (foot_mem L M h)
      (foot_mem_perpendicularLine L M h).1 hpL hpP,
    perpendicular_intersection_unique M N hNM (foot_mem M L (ultraparallel_symm h))
      (foot_mem_perpendicularLine L M h).2 hqM hqP⟩

/-- No simultaneous finite or ideal point is exactly the strict Gram criterion.
Time-like rays represent points of ℍ and nonzero null rays its ideal points. -/
theorem ultraparallel_iff_no_common_ray (L M : GeodesicLine) :
    Ultraparallel L M ↔ ¬ ∃ v : Vec, v ≠ 0 ∧ form v v ≤ 0 ∧
      form v L.outward = 0 ∧ form v M.outward = 0 := by
  constructor
  · rintro h ⟨v, hv, hnorm, hvL, hvM⟩
    let p := foot L M h
    let N := perpendicularLine L M h
    have hpL : form (coord p) L.outward = 0 := foot_mem L M h
    have hpN : form (coord p) N.outward = 0 := (foot_mem_perpendicularLine L M h).1
    have hLN : form L.outward N.outward = 0 :=
      (form_comm _ _).trans (perpendicularLine_perp L M h).1
    have hNM : form N.outward M.outward = 0 := (perpendicularLine_perp L M h).2
    have hpM : form (coord p) M.outward ≠ 0 := by
      change form (coord (foot L M h)) M.outward ≠ 0
      have hfactor : 1 - form L.outward M.outward ^ 2 =
          -(scaleNormal L.outward M.outward ^ 2) := by
        rw [scaleNormal_sq h]
        ring
      rw [coord_foot, form_smul_left, footVector, form_sub_left, form_smul_left,
        M.unit, ← pow_two (form L.outward M.outward), hfactor]
      have hs : futureSign (footVector L.outward M.outward) ≠ 0 := by
        unfold futureSign
        split <;> norm_num
      have hd := ne_of_gt (scaleNormal_pos h)
      exact mul_ne_zero (div_ne_zero hs hd) (neg_ne_zero.mpr (pow_ne_zero _ hd))
    have he := frame_expansion (coord p) L.outward N.outward v
      (form_coord_self p) L.unit N.unit hpL hpN hLN
    have hLv : form L.outward v = 0 := (form_comm _ _).trans hvL
    simp only [hLv, zero_smul, add_zero] at he
    have hz := congrArg (fun w => form w M.outward) he
    simp only [hvM, form_add_left, form_smul_left, hNM, mul_zero, add_zero] at hz
    have hzero : -form (coord p) v = 0 := (mul_eq_zero.mp hz.symm).resolve_right hpM
    rw [hzero, zero_smul, zero_add] at he
    have hs : form v v = form N.outward v ^ 2 := by
      calc
        _ = form (form N.outward v • N.outward) (form N.outward v • N.outward) :=
          congrArg (fun w => form w w) he
        _ = _ := by simp [N.unit, pow_two]
    have hn : form N.outward v = 0 := (sq_nonpos_iff _).mp (hs ▸ hnorm)
    exact hv (by simpa only [hn, zero_smul] using he)
  · intro h
    by_contra hp
    change ¬ 1 < |form L.outward M.outward| at hp
    have hs := le_of_not_gt hp
    let n := normal L.outward M.outward
    by_cases hn : n = 0
    · obtain ⟨G, _, _, hG, _⟩ := geodesicLine_parametrization L
      let p := G 0
      have hpL : form (coord p) L.outward = 0 := by
        have hmem : p ∈ Set.range G := ⟨0, rfl⟩
        rw [hG] at hmem
        exact hmem
      have he := form_normal_normal L.outward M.outward (coord p) L.outward
      change form n (normal (coord p) L.outward) = _ at he
      simp only [hn, L.unit, form_comm L.outward (coord p), hpL, zero_mul, sub_zero, one_mul] at he
      have hf : form (coord p) M.outward = 0 := by
        rw [form_comm (coord p), ← he]
        simp [form]
      refine h ⟨coord p, ?_, (form_coord_self p).le.trans (by norm_num), hpL, hf⟩
      intro hz
      have he := coord_time_pos p
      rw [hz] at he
      exact (lt_irrefl 0) he
    · have hnorm : form n n ≤ 0 := by
        change form (normal L.outward M.outward) (normal L.outward M.outward) ≤ 0
        rw [form_normal_normal, L.unit, M.unit, mul_one, form_comm M.outward L.outward,
          ← pow_two, ← sq_abs]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs)
          (show 0 ≤ 1 + |form L.outward M.outward| by positivity)]
      exact h ⟨n, hn, hnorm, form_normal_left _ _, form_normal_right _ _⟩

end Bolza.HyperbolicPolygons.Perpendicular

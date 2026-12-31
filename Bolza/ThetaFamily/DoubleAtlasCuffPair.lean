/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffDistance
public import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleAtlasCuffPair

open scoped UpperHalfPlane unitInterval
open Set Real
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThetaFamily.DoubleAtlasCuffArclength ThetaFamily.DoubleAtlasCuffFoot
open ThetaFamily.DoubleAtlasCuffDistance

private theorem next_cuff_index (i : Fin 3) :
    cuffIndex (i + 1) = seamIndex i + 1 := by
  fin_cases i <;> decide +kernel

private theorem inward_coefficient (L M : GeodesicLine) {p q : ℍ}
    (hp : p ∈ L.carrier) (hpM : p ∈ M.carrier) (hq : q ∈ L.carrier)
    (horth : L.Perpendicular M) (hside : q ∈ M.halfPlane) :
    form (coord q) M.outward = -sinh (dist p q) := by
  change form (coord q) M.outward ≤ 0 at hside
  rcases lt_or_eq_of_le hside with hlt | he
  · exact transverse_sinh L M hp hpM hq horth hlt
  · have hx := endpoint_expansion L M hp hpM hq horth
    rw [form_comm M.outward (coord q), he, zero_smul, add_zero] at hx
    have hn := congrArg (fun v => form v v) hx
    simp only [form_smul_left, form_smul_right, form_coord_self] at hn
    have hs : sinh (dist p q) = 0 := by
      nlinarith only [hn, cosh_sq_sub_sinh_sq (dist p q), sq_nonneg (sinh (dist p q))]
    rw [he, hs, neg_zero]

/-- Cosh distances for two cuff points on the same hexagon and in the
development across their common seam. The offsets are unsigned here. -/
theorem adjacent_cuff_cosh (H : RightAngledHexagon) (i : Fin 3) {p q : Piece H}
    (hp : p.val ∈ (H.line (cuffIndex i)).carrier)
    (hq : q.val ∈ (H.line (cuffIndex (i + 1))).carrier) :
    let x := dist (finish H i).val p.val
    let y := dist (start H (i + 1)).val q.val
    let d := H.length (seamIndex i)
    cosh (dist p.val q.val) = cosh d * cosh x * cosh y - sinh x * sinh y ∧
    cosh (dist p.val (reflect (H.line (seamIndex i)) q.val)) =
      cosh d * cosh x * cosh y + sinh x * sinh y := by
  let L := H.line (seamIndex i)
  let A := H.line (cuffIndex i)
  let B := H.line (cuffIndex (i + 1))
  let p₀ := (finish H i).val
  let q₀ := (start H (i + 1)).val
  let x := dist p₀ p.val
  let y := dist q₀ q.val
  let d := H.length (seamIndex i)
  have hpL : p₀ ∈ L.carrier := H.start_mem (seamIndex i)
  have hqL : q₀ ∈ L.carrier := by
    change H.vertex (cuffIndex (i + 1)) ∈ _
    rw [next_cuff_index]
    exact H.end_mem (seamIndex i)
  have hpA : p₀ ∈ A.carrier := H.end_mem (cuffIndex i)
  have hqB : q₀ ∈ B.carrier := H.start_mem (cuffIndex (i + 1))
  have hAL : A.Perpendicular L := H.right_angle (cuffIndex i)
  have hBL : B.Perpendicular L := by
    change (H.line (cuffIndex (i + 1))).Perpendicular L
    rw [next_cuff_index]
    exact (form_comm _ _).trans (H.right_angle (seamIndex i))
  have hcp : form (coord p.val) L.outward = -sinh x :=
    inward_coefficient A L hpA hpL hp hAL (mem_iInter.mp p.property (seamIndex i))
  have hcq : form (coord q.val) L.outward = -sinh y :=
    inward_coefficient B L hqB hqL hq hBL (mem_iInter.mp q.property (seamIndex i))
  have hP : coord p.val = cosh x • coord p₀ + (-sinh x) • L.outward := by
    rw [endpoint_expansion A L hpA hpL hp hAL, form_comm L.outward (coord p.val), hcp]
  have hQ : coord q.val = cosh y • coord q₀ + (-sinh y) • L.outward := by
    rw [endpoint_expansion B L hqB hqL hq hBL, form_comm L.outward (coord q.val), hcq]
  have hd : dist p₀ q₀ = d := by
    change dist (H.vertex (seamIndex i)) (H.vertex (cuffIndex (i + 1))) = _
    rw [next_cuff_index] <;> rfl
  have hpZ : form (coord p₀) L.outward = 0 := hpL
  have hqZ : form L.outward (coord q₀) = 0 := (form_comm _ _).trans hqL
  have hpair : form (coord p.val) (coord q.val) =
      -(cosh d * cosh x * cosh y) + sinh x * sinh y := by
    rw [hP, hQ]
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
      hpZ, hqZ, L.unit, form_coord, hd, mul_zero, zero_add, add_zero]
    ring
  change cosh (dist p.val q.val) = _ ∧ cosh (dist p.val (reflect L q.val)) = _
  constructor
  · linarith only [hpair, form_coord p.val q.val]
  · have h := form_coord p.val (reflect L q.val)
    rw [coord_reflect, form_sub_right, form_smul_right, hpair, hcp, hcq] at h
    nlinarith only [h]

private theorem reflected_dist_swap (L : GeodesicLine) (p q : ℍ) :
    dist q (reflect L p) = dist p (reflect L q) := by
  rw [← (reflect L).dist_eq q (reflect L p), reflect_involutive L p, dist_comm]

/-- The oriented offsets from the common seam give the signed upper
bound in the pants metric, with closed endpoints on either half-cuff. -/
theorem cyclic_cuff_cosh_le (H : RightAngledHexagon) (i : Fin 3) {x y : ℝ}
    (hx : |x| ≤ H.length (cuffIndex i))
    (hy : |y| ≤ H.length (cuffIndex (i + 1))) :
    cosh (dist
      (cuffParam H i ((H.length (cuffIndex i) + x : ℝ) : AddCircle (period H i)))
      (cuffParam H (i + 1) (y : AddCircle (period H (i + 1))))) ≤
    cosh (H.length (seamIndex i)) * cosh x * cosh y + sinh x * sinh y := by
  let a := H.length (cuffIndex i)
  let b := H.length (cuffIndex (i + 1))
  have ha : 0 < a := H.length_pos _
  have hb : 0 < b := H.length_pos _
  let u : unitInterval := ⟨(a - |x|) / a, ⟨div_nonneg (sub_nonneg.mpr hx) ha.le,
    (div_le_iff₀ ha).mpr (by linarith only [abs_nonneg x])⟩⟩
  let v : unitInterval := ⟨|y| / b, ⟨div_nonneg (abs_nonneg y) hb.le,
    (div_le_iff₀ hb).mpr (by simpa only [one_mul] using hy)⟩⟩
  have hu : a * (u : ℝ) = a - |x| := by
    change a * ((a - |x|) / a) = _
    field_simp [ha.ne'] <;> ring
  have hv : b * (v : ℝ) = |y| := by
    change b * (|y| / b) = _
    field_simp [hb.ne'] <;> ring
  let p := half H i u
  let q := half H (i + 1) v
  have hleftx (h : x ≤ 0) :
      cuffParam H i ((a + x : ℝ) : AddCircle (period H i)) = left H p := by
    have e : a + x = a * (u : ℝ) := by rw [hu, abs_of_nonpos h]; ring
    rw [e]
    exact cuffParam_left_half H i u
  have hrightx (h : 0 ≤ x) :
      cuffParam H i ((a + x : ℝ) : AddCircle (period H i)) = right H p := by
    have e : a + x = period H i - a * (u : ℝ) := by
      rw [hu, abs_of_nonneg h]
      change a + x = 2 * a - (a - x)
      ring
    rw [e]
    exact cuffParam_right_half H i u
  have hlefty (h : 0 ≤ y) :
      cuffParam H (i + 1) (y : AddCircle (period H (i + 1))) = left H q := by
    have e : y = b * (v : ℝ) := by rw [hv, abs_of_nonneg h]
    rw [e]
    exact cuffParam_left_half H (i + 1) v
  have hrighty (h : y ≤ 0) :
      cuffParam H (i + 1) (y : AddCircle (period H (i + 1))) = right H q := by
    have e : y = -(b * (v : ℝ)) := by rw [hv, abs_of_nonpos h, neg_neg]
    rw [e]
    exact cuffParam_negative_half H (i + 1) v
  have hdistx : dist (finish H i).val p.val = |x| := by
    change dist (finish H i) (half H i u) = _
    have e : dist (finish H i) (half H i u) = dist (half H i 1) (half H i u) :=
      congrArg (fun w : Piece H => dist w (half H i u)) (half H i).target.symm
    rw [e, half_dist]
    change a * |1 - (u : ℝ)| = _
    rw [abs_of_nonneg (sub_nonneg.mpr u.property.2), mul_sub, mul_one, hu] <;> ring
  have hdisty : dist (start H (i + 1)).val q.val = |y| := by
    change dist (start H (i + 1)) (half H (i + 1) v) = _
    have e : dist (start H (i + 1)) (half H (i + 1) v) =
        dist (half H (i + 1) 0) (half H (i + 1) v) :=
      congrArg (fun w : Piece H => dist w (half H (i + 1) v)) (half H (i + 1)).source.symm
    rw [e, half_dist]
    change b * |0 - (v : ℝ)| = _
    rw [zero_sub, abs_neg, abs_of_nonneg v.property.1, hv]
  obtain ⟨hsame, hmix⟩ := adjacent_cuff_cosh H i
    (H.side_subset_line _ (half_mem_side H i u))
    (H.side_subset_line _ (half_mem_side H (i + 1) v))
  change cosh (dist p.val q.val) =
    cosh (H.length (seamIndex i)) * cosh (dist (finish H i).val p.val) *
      cosh (dist (start H (i + 1)).val q.val) -
      sinh (dist (finish H i).val p.val) * sinh (dist (start H (i + 1)).val q.val) at hsame
  change cosh (dist p.val (reflect (H.line (seamIndex i)) q.val)) =
    cosh (H.length (seamIndex i)) * cosh (dist (finish H i).val p.val) *
      cosh (dist (start H (i + 1)).val q.val) +
      sinh (dist (finish H i).val p.val) * sinh (dist (start H (i + 1)).val q.val) at hmix
  rw [hdistx, hdisty] at hsame hmix
  have hupper : cosh (dist (left H p) (right H q)) ≤
      cosh (dist p.val (reflect (H.line (seamIndex i)) q.val)) :=
    cosh_strictMonoOn.monotoneOn dist_nonneg dist_nonneg (dist_cross_seam_le H i p q)
  have hupper' : cosh (dist (right H p) (left H q)) ≤
      cosh (dist p.val (reflect (H.line (seamIndex i)) q.val)) := by
    rw [dist_comm (right H p) (left H q), ← reflected_dist_swap (H.line (seamIndex i)) p.val q.val]
    exact cosh_strictMonoOn.monotoneOn dist_nonneg dist_nonneg (dist_cross_seam_le H i q p)
  change cosh (dist (cuffParam H i ((a + x : ℝ) : AddCircle (period H i)))
      (cuffParam H (i + 1) (y : AddCircle (period H (i + 1))))) ≤ _
  rcases le_total x 0 with hx' | hx' <;> rcases le_total y 0 with hy' | hy'
  · rw [hleftx hx', hrighty hy']
    apply hupper.trans
    rw [hmix, abs_of_nonpos hx', abs_of_nonpos hy', cosh_neg, cosh_neg, sinh_neg, sinh_neg]
    ring_nf <;> exact le_rfl
  · rw [hleftx hx', hlefty hy', (left_isometry H).dist_eq]
    change cosh (dist p.val q.val) ≤ _
    rw [hsame, abs_of_nonpos hx', abs_of_nonneg hy', cosh_neg, sinh_neg]
    ring_nf <;> exact le_rfl
  · rw [hrightx hx', hrighty hy', (right_isometry H).dist_eq]
    change cosh (dist p.val q.val) ≤ _
    rw [hsame, abs_of_nonneg hx', abs_of_nonpos hy', cosh_neg, sinh_neg]
    ring_nf <;> exact le_rfl
  · rw [hrightx hx', hlefty hy']
    apply hupper'.trans
    rw [hmix, abs_of_nonneg hx', abs_of_nonneg hy']

#print axioms adjacent_cuff_cosh
#print axioms cyclic_cuff_cosh_le

end Bolza.ThetaFamily.DoubleAtlasCuffPair

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasSeamDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffDistance

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasSeamDistance
open ThinPartFanMeasure (spoke)
open ThinPartNativeHalfspaces (coordinates)

private theorem spoke_in_halfPlane (L : GeodesicLine) {p q : ℍ}
    (hp : p ∈ L.halfPlane) (hq : q ∈ L.halfPlane) : spoke p q ⊆ L.halfPlane := by
  rintro w ⟨u, hu, hu', hcoord⟩
  have hscore (z : ℍ) (hz : z ∈ L.halfPlane) : affineScore L (coordinates z) ≤ 0 := by
    rw [score_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hz (by positivity)
  have hw := score_eq L w
  rw [hcoord, score_affine_two] at hw
  change form (coord w) L.outward ≤ 0
  apply nonpos_of_mul_nonpos_left _ (show 0 < 2 * w.im by positivity)
  rw [← hw]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') (hscore p hp))
    (mul_nonpos_of_nonneg_of_nonpos hu (hscore q hq))

theorem reflect_perp_halfPlane (L M : GeodesicLine) (h : M.Perpendicular L)
    {q : ℍ} (hq : q ∈ M.halfPlane) : reflect L q ∈ M.halfPlane := by
  have hm : form L.outward M.outward = 0 := (form_comm _ _).trans h
  change form (coord (reflect L q)) M.outward ≤ 0
  rw [coord_reflect, form_sub_left, form_smul_left, hm, mul_zero, sub_zero]
  exact hq

/-- The two adjacent half-planes cut out exactly the closed segment
of the middle side's carrier. The statement includes both vertices. -/
theorem mem_side_of_adjacent_halfPlanes (H : RightAngledHexagon) (i : Fin 6) {w : ℍ}
    (hw : w ∈ (H.line (i + 1)).carrier) (hA : w ∈ (H.line i).halfPlane)
    (hB : w ∈ (H.line (i + 1 + 1)).halfPlane) : w ∈ H.side (i + 1) := by
  let p := H.vertex (i + 1)
  let q := H.vertex (i + 1 + 1)
  let A := H.line i
  let B := H.line (i + 1 + 1)
  let L := H.line (i + 1)
  have hp : p ∈ L.carrier := H.start_mem (i + 1)
  have hpA : p ∈ A.carrier := H.end_mem i
  have hq : q ∈ L.carrier := H.end_mem (i + 1)
  have hqB : form (coord q) B.outward = 0 := H.start_mem (i + 1 + 1)
  have hqA : form (coord q) A.outward < 0 :=
    H.strict_side i (i + 1 + 1) (by fin_cases i <;> decide +kernel)
      (by fin_cases i <;> decide +kernel)
  have hpB : form (coord p) B.outward < 0 :=
    H.strict_side (i + 1 + 1) (i + 1) (by fin_cases i <;> decide +kernel)
      (by fin_cases i <;> decide +kernel)
  have horth : L.Perpendicular A := (form_comm _ _).trans (H.right_angle i)
  have hW := endpoint_expansion L A hp hpA hw horth
  have hQ := endpoint_expansion L A hp hpA hq horth
  let k := -form A.outward (coord q)
  let b := -form A.outward (coord w)
  let c := k * Real.cosh (dist p w) - b * Real.cosh (dist p q)
  have hk : 0 < k := by
    dsimp only [k]
    rw [form_comm A.outward (coord q)]
    exact neg_pos.mpr hqA
  have hb : 0 ≤ b := by
    dsimp only [b]
    rw [form_comm A.outward (coord w)]
    exact neg_nonneg.mpr hA
  have hform (v : Vec) :
      k * form (coord w) v = c * form (coord p) v + b * form (coord q) v := by
    rw [hW, hQ]
    simp only [form_add_left, form_smul_left]
    dsimp only [c, k, b]
    ring
  have hc : 0 ≤ c := by
    have hle : k * form (coord w) B.outward ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hB
    rw [hform, hqB, mul_zero, add_zero] at hle
    by_contra! hneg
    exact (mul_pos_of_neg_of_neg hneg hpB).not_ge hle
  refine (mem_side_iff H _ w).mpr ⟨mem_iInter.mpr fun j => ?_, hw⟩
  change form (coord w) (H.line j).outward ≤ 0
  apply nonpos_of_mul_nonpos_right _ hk
  rw [hform]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hc (H.vertex_in_halfPlane j (i + 1)))
    (mul_nonpos_of_nonneg_of_nonpos hb (H.vertex_in_halfPlane j (i + 1 + 1)))

/-- Developing opposite sheets through any chosen seam gives an upper
bound for their distance in the pants metric. -/
theorem dist_cross_seam_le (H : RightAngledHexagon) (i : Fin 3) (p q : Piece H) :
    dist (left H p) (right H q) ≤ dist p.val (reflect (H.line (seamIndex i)) q.val) := by
  let j := cuffIndex i
  let L := H.line (seamIndex i)
  let q' := reflect L q.val
  have hs : 0 ≤ form (coord q') L.outward := by
    change 0 ≤ form (coord (reflect L q.val)) L.outward
    rw [reflect_form]
    exact neg_nonneg.mpr (mem_iInter.mp q.property (seamIndex i))
  obtain ⟨w, hw, hspoke, hsum⟩ := exists_crossing_on_spoke L p.val q'
    (mem_iInter.mp p.property (seamIndex i)) hs
  have hA : w ∈ (H.line j).halfPlane :=
    spoke_in_halfPlane _ (mem_iInter.mp p.property j)
      (reflect_perp_halfPlane L _ (H.right_angle j) (mem_iInter.mp q.property j)) hspoke
  have hperp : (H.line (j + 1 + 1)).Perpendicular L :=
    (form_comm _ _).trans (H.right_angle (j + 1))
  have hB : w ∈ (H.line (j + 1 + 1)).halfPlane :=
    spoke_in_halfPlane _ (mem_iInter.mp p.property (j + 1 + 1))
      (reflect_perp_halfPlane L _ hperp (mem_iInter.mp q.property (j + 1 + 1))) hspoke
  have hside : w ∈ H.side (seamIndex i) := mem_side_of_adjacent_halfPlanes H j hw hA hB
  let z : Piece H := ⟨w, side_subset_region H _ hside⟩
  have hz : z ∈ seamSet H := mem_iUnion.mpr ⟨i, hside⟩
  calc
    _ ≤ dist (left H p) (left H z) + dist (left H z) (right H q) := dist_triangle _ _ _
    _ = dist p.val w + dist w q' := by
      rw [(left_isometry H).dist_eq, seam_identified H z hz, (right_isometry H).dist_eq]
      change dist p.val w + dist w q.val = _
      have he := (reflect L).dist_eq w q.val
      rw [reflect_fixed L hw] at he
      exact congrArg (fun d : ℝ => dist p.val w + d) he.symm
    _ = _ := hsum

#print axioms exists_crossing_on_spoke
#print axioms mem_side_of_adjacent_halfPlanes
#print axioms dist_cross_seam_le

/-- At a seam foot the reflected crossing stays in the cuff half-plane.
The mixed-sheet pants distance is therefore the same formula as at an
interior seam point. -/
theorem seam_cross_dist_at_cuff (H : RightAngledHexagon) (i j : Fin 3)
    (v : Piece H) {r : ℝ} (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (hperp : (H.line (cuffIndex j)).Perpendicular (H.line (seamIndex i)))
    (hr : ball v.val (3*r) ⊆ strictOff H {seamIndex i, cuffIndex j})
    (p q : Piece H) (hp : p.val ∈ ball v.val r) (hq : q.val ∈ ball v.val r) :
    dist (left H p) (right H q) = dist p.val (reflect (H.line (seamIndex i)) q.val) := by
  have hpc : p.val ∈ (H.line (cuffIndex j)).halfPlane :=
    mem_iInter.mp p.property (cuffIndex j)
  have hqc : reflect (H.line (seamIndex i)) q.val ∈ (H.line (cuffIndex j)).halfPlane :=
    reflect_perp_halfPlane _ _ hperp (mem_iInter.mp q.property (cuffIndex j))
  apply seam_cross_dist_of_near_region H i v hv p q hp hq
  · intro w hw hline hspoke
    apply mem_region_of_strictOff H {seamIndex i, cuffIndex j} (hr hw)
    intro k hk
    rcases mem_insert_iff.mp hk with he | he
    · rw [he]
      exact le_of_eq hline
    · rw [mem_singleton_iff.mp he]
      exact spoke_in_halfPlane _ hpc hqc hspoke
  · intro w hw k hk
    apply not_mem_side_of_strict H
    refine hr hw (seamIndex k) ?_
    intro he
    rcases mem_insert_iff.mp he with he | he
    · exact hk (seamIndex_injective he)
    · exact cuffIndex_ne_seamIndex j k (mem_singleton_iff.mp he).symm

end Bolza.ThetaFamily.DoubleAtlasCuffDistance

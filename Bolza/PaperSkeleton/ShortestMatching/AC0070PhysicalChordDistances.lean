/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.DoubleAtlasCuffPair
import Bolza.HyperbolicPolygons.Uniqueness
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exact distances of the three points in a single seam development.
The signs below are the outgoing coordinate on the first cuff and
the incoming coordinate on the second cuff. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordDistances

open Set Real
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open HyperbolicPolygons.Uniqueness (rotate rotate_length)
open ThetaFamily.CuffCircle ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThetaFamily.DoubleAtlasCuffPair (adjacent_cuff_cosh)
open private inward_coefficient from Bolza.ThetaFamily.DoubleAtlasCuffPair

private theorem next_cuff (i : Fin 3) : cuffIndex (i + 1) = seamIndex i + 1 := by
  fin_cases i <;> decide +kernel

/-- Two points on the incoming cuff, on opposite sides of the developed
seam, have exactly the sum of their two foot distances. This also covers
a fold at the foot. -/
theorem cosh_dist_across_incoming_cuff (H : RightAngledHexagon) (i : Fin 3)
    (b o : Piece H) (hb : b.val ∈ H.side (cuffIndex (i + 1)))
    (ho : o.val ∈ H.side (cuffIndex (i + 1))) :
    cosh (dist b.val (reflect (H.line (seamIndex i)) o.val)) =
      cosh (dist (start H (i + 1)).val b.val + dist (start H (i + 1)).val o.val) := by
  let J := H.line (seamIndex i)
  let C := H.line (cuffIndex (i + 1))
  let v := (start H (i + 1)).val
  let x := dist v b.val
  let y := dist v o.val
  have hvJ : v ∈ J.carrier := by
    change H.vertex (cuffIndex (i + 1)) ∈ _
    rw [next_cuff]
    exact H.end_mem (seamIndex i)
  have hvC : v ∈ C.carrier := H.start_mem _
  have hperp : C.Perpendicular J := by
    change (H.line (cuffIndex (i + 1))).Perpendicular J
    rw [next_cuff]
    exact (form_comm _ _).trans (H.right_angle (seamIndex i))
  have hbC : b.val ∈ C.carrier := H.side_subset_line _ hb
  have hoC : o.val ∈ C.carrier := H.side_subset_line _ ho
  have hbJ : form (coord b.val) J.outward = -sinh x :=
    inward_coefficient C J hvC hvJ hbC hperp (mem_iInter.mp b.property (seamIndex i))
  have hoJ : form (coord o.val) J.outward = -sinh y :=
    inward_coefficient C J hvC hvJ hoC hperp (mem_iInter.mp o.property (seamIndex i))
  have hB : coord b.val = cosh x • coord v + (-sinh x) • J.outward := by
    rw [endpoint_expansion C J hvC hvJ hbC hperp, form_comm J.outward (coord b.val), hbJ]
  have hO : coord (reflect J o.val) = cosh y • coord v + sinh y • J.outward := by
    rw [coord_reflect, hoJ, endpoint_expansion C J hvC hvJ hoC hperp,
      form_comm J.outward (coord o.val), hoJ, add_sub_assoc, ← sub_smul]
    rw [show -sinh y - 2 * -sinh y = sinh y by ring]
  have hv₀ : form (coord v) J.outward = 0 := hvJ
  have hv₁ : form J.outward (coord v) = 0 := (form_comm _ _).trans hv₀
  have h := form_coord b.val (reflect J o.val)
  rw [hB, hO] at h
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_coord_self, hv₀, hv₁, J.unit, mul_zero, zero_add, add_zero, mul_one] at h
  change cosh (dist b.val (reflect J o.val)) = cosh (x + y)
  rw [cosh_add]
  nlinarith only [h]

/-- Read all three exact cosh distances in one marked development.
The branch points on the incoming cuff are developed on its two banks. -/
theorem exact_three_cosh (H : RightAngledHexagon) (i : Fin 3) (M : ℍ ≃ᵢ ℍ)
    (a o b : Piece H) (ha : a.val ∈ H.side (cuffIndex i))
    (ho : o.val ∈ H.side (cuffIndex (i + 1))) (hb : b.val ∈ H.side (cuffIndex (i + 1))) :
    let q := -dist (finish H i).val a.val
    let r := -dist (start H (i + 1)).val o.val
    let r' := dist (start H (i + 1)).val b.val
    let O := M (reflect (H.line (seamIndex i)) o.val)
    let A := M a.val
    let B := M b.val
    let C := cosh (H.length (seamIndex i))
    cosh (dist B O) = cosh (r - r') ∧
      cosh (dist O A) = C * cosh q * cosh r + sinh q * sinh r ∧
      cosh (dist B A) = C * cosh q * cosh r' + sinh q * sinh r' := by
  obtain ⟨_, hcross⟩ := adjacent_cuff_cosh H i
    (H.side_subset_line _ ha) (H.side_subset_line _ ho)
  obtain ⟨hsame, _⟩ := adjacent_cuff_cosh H i
    (H.side_subset_line _ ha) (H.side_subset_line _ hb)
  dsimp only
  simp only [M.dist_eq, cosh_neg, sinh_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [cosh_dist_across_incoming_cuff H i b o hb ho]
    rw [show -dist (start H (i + 1)).val o.val - dist (start H (i + 1)).val b.val =
      -(dist (start H (i + 1)).val b.val + dist (start H (i + 1)).val o.val) by ring, cosh_neg]
  · rw [dist_comm (reflect (H.line (seamIndex i)) o.val), hcross]
    ring
  · rw [dist_comm b.val, hsame]
    ring

private theorem dist_half_from_start (H : RightAngledHexagon) (j : Fin 3) (u : unitInterval) :
    dist (start H j).val (half H j u).val = H.length (cuffIndex j) * (u : ℝ) := by
  change dist (start H j) (half H j u) = _
  have hstart : dist (start H j) (half H j u) =
      dist (half H j 0) (half H j u) :=
    congrArg (fun p : Piece H => dist p (half H j u)) (half H j).source.symm
  rw [hstart, half_dist]
  change H.length (cuffIndex j) * |0 - (u : ℝ)| = _
  rw [zero_sub, abs_neg, abs_of_nonneg u.property.1]

/-- Complementary half-cuff parameters give a separation of exactly one
half-cuff length in the common plane development. -/
theorem cosh_dist_complementary_cuff_points (H : RightAngledHexagon) (i : Fin 3)
    (u : unitInterval) :
    cosh (dist (half H (i + 1) (unitInterval.symm u)).val
      (reflect (H.line (seamIndex i)) (half H (i + 1) u).val)) =
      cosh (H.length (cuffIndex (i + 1))) := by
  rw [cosh_dist_across_incoming_cuff H i _ _ (half_mem_side _ _ _) (half_mem_side _ _ _),
    dist_half_from_start, dist_half_from_start, unitInterval.coe_symm_eq]
  congr 1
  ring

/-- The three half-cuff lengths give the exact coefficient of the
developed distance formula for the chosen cyclic seam. -/
theorem cosh_cyclic_seam (H : RightAngledHexagon) (i : Fin 3) :
    cosh (H.length (seamIndex i)) =
      (cosh (H.length (cuffIndex (i + 2))) +
        cosh (H.length (cuffIndex i)) * cosh (H.length (cuffIndex (i + 1)))) /
      (sinh (H.length (cuffIndex i)) * sinh (H.length (cuffIndex (i + 1)))) := by
  have h₂ : cuffIndex i + 2 = cuffIndex (i + 1) := by fin_cases i <;> decide +kernel
  have h₄ : cuffIndex i + 4 = cuffIndex (i + 2) := by fin_cases i <;> decide +kernel
  have h := hexagon_cosine (rotate H (cuffIndex i))
  simp only [rotate_length, add_zero, h₂, h₄] at h
  apply (eq_div_iff (mul_pos (sinh_pos_iff.mpr (H.length_pos _))
    (sinh_pos_iff.mpr (H.length_pos _))).ne').mpr
  change cosh (H.length (cuffIndex i + 1)) * _ = _
  linear_combination -h

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordDistances

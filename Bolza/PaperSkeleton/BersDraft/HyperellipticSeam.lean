/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticPants
public import Bolza.PaperSkeleton.BersDraft.HyperellipticMidpoint
public import Bolza.ThetaFamily.DoubleDecomposition.PantsInterior
import Bolza.HyperbolicPolygons.Perpendicular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticSeam

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPolygons.Perpendicular (perpendicular_intersection_unique)
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior
open ThetaFamily.Symmetry.HexagonRelabel
open HyperellipticHexagon HyperellipticPants HyperellipticMidpoint

private theorem midpoint_region (H : RightAngledHexagon) :
    midpoint (H.vertex 3) (H.vertex 4) ∈ region H := by
  apply mem_iInter.mpr
  intro j
  have h₃ : form (coord (H.vertex 3)) (H.line j).outward ≤ 0 := H.vertex_in_halfPlane j 3
  have h₄ : form (coord (H.vertex 4)) (H.line j).outward ≤ 0 := H.vertex_in_halfPlane j 4
  change form (coord (midpoint (H.vertex 3) (H.vertex 4))) (H.line j).outward ≤ 0
  rw [coord_midpoint, form_smul_left, form_add_left]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos h₃ h₄)

/-- The midpoint of the seam from the first loop end to the second loop end. -/
@[no_expose] def seamMidpoint (H : RightAngledHexagon) : Piece H :=
  ⟨midpoint (H.vertex 3) (H.vertex 4), midpoint_region H⟩

theorem seamMidpoint_val (H : RightAngledHexagon) :
    (seamMidpoint H).val = midpoint (H.vertex 3) (H.vertex 4) := by
  unfold seamMidpoint
  rfl

private theorem midpoint_on_line (H : RightAngledHexagon) :
    (seamMidpoint H).val ∈ (H.line 3).carrier := by
  have h₃ : form (coord (H.vertex 3)) (H.line 3).outward = 0 := H.start_mem 3
  have h₄ : form (coord (H.vertex 4)) (H.line 3).outward = 0 := H.end_mem 3
  change form (coord (seamMidpoint H).val) (H.line 3).outward = 0
  rw [seamMidpoint_val, coord_midpoint, form_smul_left, form_add_left, h₃, h₄, add_zero, mul_zero]

theorem seamMidpoint_mem_seam (H : RightAngledHexagon) : seamMidpoint H ∈ seamSet H := by
  change (seamMidpoint H).val ∈ seams H
  exact mem_iUnion.mpr ⟨1, (mem_side_iff H 3 _).mpr ⟨(seamMidpoint H).property, midpoint_on_line H⟩⟩

theorem seamMidpoint_strict (H : RightAngledHexagon) : seamMidpoint H ∈ strictCuffs H := by
  intro j
  have h₃ : form (coord (H.vertex 3)) (H.line (cuffIndex j)).outward ≤ 0 :=
    H.vertex_in_halfPlane _ _
  have h₄ : form (coord (H.vertex 4)) (H.line (cuffIndex j)).outward ≤ 0 :=
    H.vertex_in_halfPlane _ _
  have hcase : (3 ≠ cuffIndex j ∧ 3 ≠ cuffIndex j + 1) ∨
      (4 ≠ cuffIndex j ∧ 4 ≠ cuffIndex j + 1) := by fin_cases j <;> decide +kernel
  change form (coord (seamMidpoint H).val) (H.line (cuffIndex j)).outward < 0
  rw [seamMidpoint_val, coord_midpoint, form_smul_left, form_add_left]
  apply mul_neg_of_pos_of_neg (by positivity)
  rcases hcase with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact add_neg_of_neg_of_nonpos (H.strict_side _ _ h₀ h₁) h₄
  · exact add_neg_of_nonpos_of_neg h₃ (H.strict_side _ _ h₀ h₁)

private theorem eq_midpoint_of_seam_equidistant (H : RightAngledHexagon) {z : ℍ}
    (hz : z ∈ (H.line 3).carrier) (he : dist z (H.vertex 3) = dist z (H.vertex 4)) :
    z = (seamMidpoint H).val := by
  let v := coord (H.vertex 3) - coord (H.vertex 4)
  have hd : 0 < dist (H.vertex 3) (H.vertex 4) := H.length_pos 3
  have hcosh : 1 < Real.cosh (dist (H.vertex 3) (H.vertex 4)) := by
    simpa only [Real.cosh_zero] using (Real.cosh_strictMonoOn (le_refl (0 : ℝ)) hd.le hd)
  have hv : 0 < form v v := by
    simp only [v, form_sub_left, form_sub_right, form_coord_self, form_coord,
      dist_self, Real.cosh_zero, dist_comm (H.vertex 4) (H.vertex 3)]
    linarith only [hcosh]
  let d := (Real.sqrt (form v v))⁻¹
  have hu : form (d • v) (d • v) = 1 := by
    rw [form_smul_left, form_smul_right]
    dsimp only [d]
    field_simp [(Real.sqrt_pos.2 hv).ne'] <;> nlinarith only [Real.sq_sqrt hv.le]
  let L : GeodesicLine := ⟨d • v, hu⟩
  have h₃ : form (coord (H.vertex 3)) (H.line 3).outward = 0 := H.start_mem 3
  have h₄ : form (coord (H.vertex 4)) (H.line 3).outward = 0 := H.end_mem 3
  have hperp : L.Perpendicular (H.line 3) := by
    change form (d • v) (H.line 3).outward = 0
    simp only [v, form_smul_left, form_sub_left, h₃, h₄, sub_self, mul_zero]
  have hb (w : ℍ) (hw : dist w (H.vertex 3) = dist w (H.vertex 4)) : w ∈ L.carrier := by
    change form (coord w) (d • v) = 0
    simp only [v, form_smul_right, form_sub_right, form_coord, hw, sub_self, mul_zero]
  have hm := (dist_midpoint_left (H.vertex 3) (H.vertex 4)).trans
    (dist_midpoint_right (H.vertex 3) (H.vertex 4)).symm
  exact perpendicular_intersection_unique L (H.line 3) hperp
    (hb _ (by simpa only [seamMidpoint_val] using hm)) (midpoint_on_line H) (hb z he) hz

private theorem side_strict_of_vertices (H : RightAngledHexagon) {i j : Fin 6}
    {z : ℍ} (hz : z ∈ H.side j) (h₀ : j ≠ i) (h₁ : j ≠ i + 1)
    (h₂ : j + 1 ≠ i) (h₃ : j + 1 ≠ i + 1) : form (coord z) (H.line i).outward < 0 := by
  obtain ⟨s, hs₀, hs₁, hs⟩ := hz
  have hp : affineScore (H.line i) (ThinPartNativeHalfspaces.coordinates (H.vertex j)) < 0 := by
    rw [score_eq]
    exact mul_neg_of_neg_of_pos (H.strict_side i j h₀ h₁) (by positivity)
  have hq : affineScore (H.line i) (ThinPartNativeHalfspaces.coordinates (H.vertex (j + 1))) < 0 := by
    rw [score_eq]
    exact mul_neg_of_neg_of_pos (H.strict_side i (j + 1) h₂ h₃) (by positivity)
  suffices h : affineScore (H.line i) (ThinPartNativeHalfspaces.coordinates z) < 0 by
    rw [score_eq] at h
    exact neg_of_mul_neg_left h (by positivity)
  rw [hs, score_affine_two]
  rcases eq_or_lt_of_le hs₀ with hs₀ | hs₀
  · rw [← hs₀, sub_zero, one_mul, zero_mul, add_zero]
    exact hp
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs₁) hp.le)
      (mul_neg_of_pos_of_neg hs₀ hq)

private theorem reflected_vertex_three {H : RightAngledHexagon} (S : HexagonReflection H) :
    S.ambient (H.vertex 3) = H.vertex 4 := S.vertex 3

private theorem reflected_vertex_four {H : RightAngledHexagon} (S : HexagonReflection H) :
    S.ambient (H.vertex 4) = H.vertex 3 := S.vertex 4

theorem pieceReflection_seamMidpoint {H : RightAngledHexagon} (S : HexagonReflection H) :
    pieceReflection S (seamMidpoint H) = seamMidpoint H := by
  apply Subtype.ext
  change S.ambient (seamMidpoint H).val = (seamMidpoint H).val
  rw [seamMidpoint_val]
  let m := midpoint (H.vertex 3) (H.vertex 4)
  apply eq_midpoint_of_dists
  · calc
      dist (S.ambient m) (H.vertex 3) = dist (S.ambient m) (S.ambient (H.vertex 4)) :=
        congrArg (dist (S.ambient m)) (reflected_vertex_four S).symm
      _ = dist m (H.vertex 4) := S.ambient.dist_eq _ _
      _ = _ := dist_midpoint_right _ _
  · calc
      dist (S.ambient m) (H.vertex 4) = dist (S.ambient m) (S.ambient (H.vertex 3)) :=
        congrArg (dist (S.ambient m)) (reflected_vertex_three S).symm
      _ = dist m (H.vertex 3) := S.ambient.dist_eq _ _
      _ = _ := dist_midpoint_left _ _

/-- The center of the middle seam is the only hexagon-reflection fixed
point that survives exchanging the two sheets of the pants. -/
theorem eq_seamMidpoint_of_fixed_seam {H : RightAngledHexagon} (S : HexagonReflection H)
    {p : Piece H} (hp : p ∈ seamSet H) (hfix : pieceReflection S p = p) : p = seamMidpoint H := by
  change p.val ∈ seams H at hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  have he : S.ambient p.val = p.val := congrArg Subtype.val hfix
  have hswap : p.val ∈ H.side (sideIndex 0 true (seamIndex j)) :=
    (S.side_iff _ _).mp (by rwa [he])
  fin_cases j
  · have hn := side_strict_of_vertices H (i := 5) (j := 1) hj
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (hn.ne (H.side_subset_line 5 hswap)).elim
  · apply Subtype.ext
    apply eq_midpoint_of_seam_equidistant H (H.side_subset_line 3 hj)
    calc
      dist p.val (H.vertex 3) = dist (S.ambient p.val) (S.ambient (H.vertex 3)) :=
        (S.ambient.dist_eq _ _).symm
      _ = dist p.val (H.vertex 4) := by rw [he, reflected_vertex_three]
  · have hn := side_strict_of_vertices H (i := 1) (j := 5) hj
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (hn.ne (H.side_subset_line 1 hswap)).elim

theorem pantsReflection_seamMidpoint {H : RightAngledHexagon} (S : HexagonReflection H) :
    pantsReflection S (left H (seamMidpoint H)) = left H (seamMidpoint H) := by
  change pantsReflection S (pieceInclusion H false (seamMidpoint H)) = _
  rw [pantsReflection_incl, pieceReflection_seamMidpoint]
  exact (seam_identified H _ (seamMidpoint_mem_seam H)).symm

theorem eq_seamMidpoint_of_fixed_pants {H : RightAngledHexagon} (S : HexagonReflection H)
    {p : Pants H} (h : pantsReflection S p = p) : p = left H (seamMidpoint H) := by
  have hp : p ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ p
  rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change pantsReflection S (pieceInclusion H false q) = left H q at h
    rw [pantsReflection_incl] at h
    have he := (left_eq_right_iff H q (pieceReflection S q)).mp h.symm
    rw [eq_seamMidpoint_of_fixed_seam S he.2 he.1.symm]
  · change pantsReflection S (pieceInclusion H true q) = right H q at h
    rw [pantsReflection_incl] at h
    have he := (left_eq_right_iff H (pieceReflection S q) q).mp h
    have hq : q ∈ seamSet H := he.1 ▸ he.2
    rw [eq_seamMidpoint_of_fixed_seam S hq he.1]
    exact (seam_identified H _ (seamMidpoint_mem_seam H)).symm

end Bolza.PaperSkeleton.BersDraft.HyperellipticSeam

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Frames
public import Bolza.ThetaFamily.DoubleAtlasCuffAxis
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.AxisFrames

open scoped UpperHalfPlane
open Set Real
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open HyperbolicPolygons.Frames HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.DoubleAtlasCuffAxis

/-- The first coordinate points forward along the cuff, and the second
points outward from the hexagon. -/
def axisFrame (H : RightAngledHexagon) (j : Fin 3) : Frame where
  origin := H.vertex (cuffIndex j)
  first := -(H.line (cuffIndex j - 1)).outward
  second := (H.line (cuffIndex j)).outward
  first_unit := by simp only [form_neg_left, form_neg_right, neg_neg, GeodesicLine.unit]
  second_unit := (H.line (cuffIndex j)).unit
  origin_first := by
    have h := H.end_mem (cuffIndex j - 1)
    rw [sub_add_cancel] at h
    rw [form_neg_right]
    exact neg_eq_zero.mpr h
  origin_second := H.start_mem (cuffIndex j)
  first_second := by
    have h := H.right_angle (cuffIndex j - 1)
    rw [sub_add_cancel] at h
    rw [form_neg_left]
    exact neg_eq_zero.mpr h

variable {H : RightAngledHexagon} {j : Fin 3}

/-- The two anchor distances fix the signed coordinate of every point
on the actual cuff axis. -/
theorem cuff_axis_coefficients (A : CuffAxis H j) (u : ℝ) :
    let F := axisFrame H j;
    -form (coord F.origin) (coord (A.G u)) = cosh u ∧
      form F.first (coord (A.G u)) = sinh u ∧
      form F.second (coord (A.G u)) = 0 := by
  dsimp only
  let F := axisFrame H j
  let k := cuffIndex j
  let d := H.length k
  let L := H.line k
  let M := H.line (k - 1)
  have he : k - 1 + 1 = k := sub_add_cancel k 1
  have h₀ : A.G 0 = F.origin := axis_start A
  have hd : A.G d = H.vertex (k + 1) := axis_finish A
  have hdpos : 0 < d := H.length_pos k
  have hs (v : ℝ) : A.G v ∈ L.carrier := A.carrier ▸ mem_range_self v
  have h0 (v : ℝ) : -form (coord F.origin) (coord (A.G v)) = cosh v := by
    rw [← h₀, form_coord, neg_neg, A.iso.dist_eq, Real.dist_eq, zero_sub, cosh_abs, cosh_neg]
  have h2 (v : ℝ) : form F.second (coord (A.G v)) = 0 :=
    (form_comm _ _).trans (hs v)
  have hn : form (coord (A.G d)) M.outward < 0 := by
    rw [hd]
    apply H.strict_side
    · dsimp [k]
      fin_cases j <;> decide +kernel
    · rw [he]
      dsimp [k]
      fin_cases j <;> decide +kernel
  have hm : A.G 0 ∈ M.carrier := by
    rw [h₀]
    change H.vertex k ∈ (H.line (k - 1)).carrier
    simpa only [he] using H.end_mem (k - 1)
  have ho : L.Perpendicular M := by
    have h := H.right_angle (k - 1)
    rw [he] at h
    exact (form_comm _ _).trans h
  have hdist : dist (A.G 0) (A.G d) = d := by
    rw [A.iso.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hdpos]
  have h1d : form F.first (coord (A.G d)) = sinh d := by
    change form (-M.outward) (coord (A.G d)) = _
    rw [form_neg_left, form_comm M.outward]
    rw [transverse_sinh L M (hs 0) hm (hs d) ho hn, hdist, neg_neg]
  have hv (v : ℝ) :
      coord (A.G v) = F.combine (cosh v) (form F.first (coord (A.G v))) 0 := by
    calc
      _ = F.combine (-form (coord F.origin) (coord (A.G v)))
          (form F.first (coord (A.G v))) (form F.second (coord (A.G v))) := F.expand _
      _ = _ := by rw [h0, h2]
  have h := form_coord (A.G u) (A.G d)
  rw [hv u, hv d, h1d, F.combinations_form, A.iso.dist_eq, Real.dist_eq,
    cosh_abs, cosh_sub] at h
  have h1 : form F.first (coord (A.G u)) = sinh u := by
    apply mul_right_cancel₀ (ne_of_gt (sinh_pos_iff.mpr hdpos))
    linarith only [h]
  exact ⟨h0 u, h1, h2 u⟩

/-- The Lorentz frame isometry preserves signed arclength and the
outward-normal score when moving between two different cuffs. -/
theorem cuff_axis_move {H' : RightAngledHexagon} {j' : Fin 3}
    (A : CuffAxis H j) (B : CuffAxis H' j') :
    let E := (axisFrame H j).isometry (axisFrame H' j');
    (∀ u : ℝ, E (A.G u) = B.G u) ∧
      ∀ z : ℍ, form (coord (E z)) (H'.line (cuffIndex j')).outward =
        form (coord z) (H.line (cuffIndex j)).outward := by
  dsimp only
  let F := axisFrame H j
  let G := axisFrame H' j'
  constructor
  · intro u
    obtain ⟨h0, h1, h2⟩ := cuff_axis_coefficients A u
    obtain ⟨k0, k1, k2⟩ := cuff_axis_coefficients B u
    apply coord_injective
    change coord (F.isometry G (A.G u)) = coord (B.G u)
    rw [F.coord_isometry]
    change G.combine (-form (coord F.origin) (coord (A.G u)))
      (form F.first (coord (A.G u))) (form F.second (coord (A.G u))) = _
    rw [h0, h1, h2]
    exact ((G.expand (coord (B.G u))).trans (by rw [k0, k1, k2])).symm
  · intro z
    change form (coord (F.isometry G z)) G.second = form (coord z) F.second
    rw [F.coord_isometry, ← F.transport_second G, F.transport_form]

end Bolza.ThetaFamily.Dumbbell.AxisFrames

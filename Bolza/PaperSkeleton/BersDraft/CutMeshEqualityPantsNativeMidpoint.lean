/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticMidpoint
public import Bolza.ThinPartFanTriangles
import Bolza.Gendulphe.TorusModel.Midpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint

open Real Set
open HyperbolicPolygons.Coordinates
open HyperellipticMidpoint
open ThinPartNativeHalfspaces ThinPartFanMeasure
open scoped UpperHalfPlane

/-- Native midpoints commute with the actual deck isometries. -/
theorem isometry_midpoint (g : ℍ ≃ᵢ ℍ) (p q : ℍ) :
    g (midpoint p q) = midpoint (g p) (g q) := by
  apply eq_midpoint_of_dists
  · rw [g.dist_eq, g.dist_eq, dist_midpoint_left]
  · rw [g.dist_eq, g.dist_eq, dist_midpoint_right]

/-- The normalized hyperboloid midpoint is strictly between the two
vertices in the native affine spoke coordinate. -/
theorem midpoint_affine (p q : ℍ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      coordinates (midpoint p q) = (1 - t) • coordinates p + t • coordinates q := by
  have hd := Gendulphe.TorusModel.Midpoint.midpoint_distances p q
  have he := eq_midpoint_of_dists hd.1 hd.2
  rw [← he]
  exact Gendulphe.TorusModel.Midpoint.midpoint_affine p q

theorem midpoint_mem_spoke (p q : ℍ) : midpoint p q ∈ spoke p q := by
  obtain ⟨t, ht, ht', he⟩ := midpoint_affine p q
  exact ⟨t, ht.le, ht'.le, he⟩

private theorem cosh_triangle_inequality_polynomial (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : |a - b| ≤ c) (hu : c ≤ a + b) :
    cosh a ^ 2 + cosh b ^ 2 + cosh c ^ 2 - 1 ≤
      2 * cosh a * cosh b * cosh c := by
  have hlo : cosh (a - b) ≤ cosh c :=
    cosh_le_cosh.mpr (by rwa [abs_of_nonneg hc])
  have hhi : cosh c ≤ cosh (a + b) :=
    cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hc, abs_of_nonneg (add_nonneg ha hb)] using hu)
  rw [cosh_sub] at hlo
  rw [cosh_add] at hhi
  let A := cosh a
  let B := cosh b
  let C := cosh c
  let S := sinh a * sinh b
  have h₀ : 0 ≤ C - A * B + S := by dsimp [A, B, C, S]; linarith only [hlo]
  have h₁ : 0 ≤ A * B + S - C := by dsimp [A, B, C, S]; linarith only [hhi]
  have hp := mul_nonneg h₀ h₁
  have he : (C - A * B + S) * (A * B + S - C) =
      1 - A ^ 2 - B ^ 2 - C ^ 2 + 2 * A * B * C := by
    calc
      _ = sinh a ^ 2 * sinh b ^ 2 - (C - A * B) ^ 2 := by dsimp [S]; ring
      _ = _ := by rw [sinh_sq, sinh_sq]; dsimp [A, B]; ring
  rw [he] at hp
  change A ^ 2 + B ^ 2 + C ^ 2 - 1 ≤ 2 * A * B * C
  linarith only [hp]

private theorem cosh_dist_midpoints (x y z : ℍ) :
    cosh (dist (midpoint x y) (midpoint x z)) =
      (1 + cosh (dist x y) + cosh (dist x z) + cosh (dist y z)) /
        ((2 * cosh (dist x y / 2)) * (2 * cosh (dist x z / 2))) := by
  have h := form_coord (midpoint x y) (midpoint x z)
  rw [coord_midpoint x y, coord_midpoint x z, form_smul_left, form_smul_right,
    form_add_left, form_add_right, form_add_right, form_coord_self x, form_coord x z,
    form_coord y x, form_coord y z, dist_comm y x] at h
  have ha : cosh (dist x y / 2) ≠ 0 := (cosh_pos _).ne'
  have hb : cosh (dist x z / 2) ≠ 0 := (cosh_pos _).ne'
  field_simp [ha, hb] at h ⊢ <;> nlinarith only [h]

private theorem cosh_double (t : ℝ) : cosh (2 * t) = 2 * cosh t ^ 2 - 1 := by
  rw [cosh_two_mul, sinh_sq]
  ring

/-- Joining the two edge midpoints from a common vertex gives a segment
of length at most half the opposite side. -/
theorem dist_midpoints_le_half (x y z : ℍ) :
    dist (midpoint x y) (midpoint x z) ≤ dist y z / 2 := by
  let a := dist x y / 2
  let b := dist x z / 2
  let c := dist y z / 2
  have ha : 0 ≤ a := div_nonneg dist_nonneg two_pos.le
  have hb : 0 ≤ b := div_nonneg dist_nonneg two_pos.le
  have hc : 0 ≤ c := div_nonneg dist_nonneg two_pos.le
  have hl : |a - b| ≤ c := by
    rw [abs_le]
    have h₀ := dist_triangle x z y
    have h₁ := dist_triangle x y z
    rw [dist_comm z y] at h₀
    dsimp [a, b, c]
    constructor <;> linarith only [h₀, h₁]
  have hu : c ≤ a + b := by
    have h := dist_triangle y x z
    rw [dist_comm y x] at h
    dsimp [a, b, c]
    linarith only [h]
  have hp := cosh_triangle_inequality_polynomial a b c ha hb hc hl hu
  have hcosh : cosh (dist (midpoint x y) (midpoint x z)) ≤ cosh c := by
    rw [cosh_dist_midpoints, show dist x y = 2 * a by dsimp [a]; ring,
      show dist x z = 2 * b by dsimp [b]; ring,
      show dist y z = 2 * c by dsimp [c]; ring]
    simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), cosh_double]
    apply (div_le_iff₀ (mul_pos (mul_pos two_pos (cosh_pos a))
      (mul_pos two_pos (cosh_pos b)))).mpr
    nlinarith only [hp]
  simpa only [abs_of_nonneg dist_nonneg, abs_of_nonneg hc] using (cosh_le_cosh.mp hcosh)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint

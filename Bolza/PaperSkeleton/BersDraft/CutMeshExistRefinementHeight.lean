/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementHeight

open Set
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles ThinPartTriangleSquare
open CutMeshTriangleBoundary
open scoped UpperHalfPlane

/-- An affine height in the native affine coordinates, scaled by an arbitrary scalar. -/
def height (p q : ℍ) (s : ℝ) (w : ℍ) : ℝ := s * determinant p q w

theorem height_triangle_formula (p q : ℍ) (s : ℝ) {x y z w : ℍ} {a b : ℝ}
    (hw : coordinates w =
      (1 - a - b) • coordinates x + a • coordinates y + b • coordinates z) :
    height p q s w = (1 - a - b) * height p q s x +
      a * height p q s y + b * height p q s z := by
  unfold height determinant
  rw [hw]
  dsimp
  ring

theorem height_segment_formula (p q : ℍ) (s : ℝ) {x y w : ℍ} {a : ℝ}
    (hw : coordinates w = (1 - a) • coordinates x + a • coordinates y) :
    height p q s w = (1 - a) * height p q s x + a * height p q s y := by
  have hw' : coordinates w =
      (1 - a - 0) • coordinates x + a • coordinates y + (0 : ℝ) • coordinates x := by
    simpa only [sub_zero, zero_smul, add_zero] using hw
  simpa only [sub_zero, zero_mul, add_zero] using height_triangle_formula p q s hw'

theorem height_nonneg_on_triangle {p q x y z w : ℍ} {s : ℝ}
    (hx : 0 ≤ height p q s x) (hy : 0 ≤ height p q s y) (hz : 0 ≤ height p q s z)
    (hw : w ∈ triangle x y z) : 0 ≤ height p q s w := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hw
  rw [height_triangle_formula p q s he]
  have h₀ : 0 ≤ 1 - a - b := by linarith only [hab]
  exact add_nonneg (add_nonneg (mul_nonneg h₀ hx) (mul_nonneg ha hy)) (mul_nonneg hb hz)

theorem height_nonpos_on_triangle {p q x y z w : ℍ} {s : ℝ}
    (hx : height p q s x ≤ 0) (hy : height p q s y ≤ 0) (hz : height p q s z ≤ 0)
    (hw : w ∈ triangle x y z) : height p q s w ≤ 0 := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hw
  rw [height_triangle_formula p q s he]
  have h₀ : 0 ≤ 1 - a - b := by linarith only [hab]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₀ hx)
    (mul_nonpos_of_nonneg_of_nonpos ha hy)) (mul_nonpos_of_nonneg_of_nonpos hb hz)

theorem triangle_zero_eq_baseSpoke {p q x y z : ℍ} {s : ℝ}
    (hx : height p q s x ≠ 0) (hy : height p q s y = 0) (hz : height p q s z = 0) :
    triangle x y z ∩ {w | height p q s w = 0} = spoke y z := by
  ext w
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, he⟩, hw⟩
    change height p q s w = 0 at hw
    rw [height_triangle_formula p q s he, hy, hz, mul_zero, mul_zero, add_zero, add_zero] at hw
    have h₀ : 1 - a - b = 0 := (mul_eq_zero.mp hw).resolve_right hx
    have hab' : a = 1 - b := by linarith only [h₀]
    refine ⟨b, hb, by linarith only [ha, hab], ?_⟩
    rw [h₀, zero_smul, zero_add, hab'] at he
    exact he
  · intro hw
    refine ⟨baseSpoke_subset_triangle x y z hw, ?_⟩
    obtain ⟨a, _, _, he⟩ := hw
    change height p q s w = 0
    rw [height_segment_formula p q s he, hy, hz, mul_zero, mul_zero, add_zero]

theorem triangle_zero_eq_firstVertex {p q x y z : ℍ} {s : ℝ}
    (hx : height p q s x = 0) (hy : height p q s y < 0) (hz : height p q s z < 0) :
    triangle x y z ∩ {w | height p q s w = 0} = {x} := by
  ext w
  constructor
  · rintro ⟨⟨a, b, ha, hb, _, he⟩, hw⟩
    change height p q s w = 0 at hw
    rw [height_triangle_formula p q s he, hx, mul_zero, zero_add] at hw
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ha hy.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hb hz.le
    have ha' : a = 0 :=
      (mul_eq_zero.mp (by linarith only [hw, h₁, h₂] : a * height p q s y = 0)).resolve_right hy.ne
    have hb' : b = 0 :=
      (mul_eq_zero.mp (by linarith only [hw, h₁, h₂] : b * height p q s z = 0)).resolve_right hz.ne
    exact mem_singleton_iff.mpr (coordinates_injective (by simpa [ha', hb'] using he))
  · intro hw
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩, hx⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementHeight

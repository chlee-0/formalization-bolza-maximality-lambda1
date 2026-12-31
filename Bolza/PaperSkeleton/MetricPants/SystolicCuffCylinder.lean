/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.FermiStrips
import Bolza.PaperSkeleton.BersDraft.BoxTraceAreaDisplacement
import Mathlib.Tactic.Linarith

/-! A systolic radius test for a single cuff cylinder. The angular
coordinate is reduced modulo its primitive period before the comparison
with the cover displacement. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SystolicCuffCylinder

open Model ClosedGeodesics ClosedGeodesicsLoops
open Straightening.Simplicity
open MetricPants.FermiStrips (chart chart_add_int radial_distance)
open BersDraft.BoxTraceAreaDisplacement (systole_le_displacement)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- Under the systolic radius test, two points of the same closed cuff
band project to the same point exactly when their radial coordinates
agree and their angular coordinates differ by a full period. -/
theorem projection_eq_iff (A : AxisData X g) {w : ℝ}
    (hWidth : 2 * w + translationLength X g / 2 < (systole X).toReal)
    {u v : ℝ × ℝ} (hu : |u.1| ≤ w) (hv : |v.1| ≤ w) :
    X.projection (chart A u) = X.projection (chart A v) ↔
      ∃ n : ℤ, (u.1, u.2 + (n : ℝ)) = v := by
  constructor
  · intro hπ
    let n : ℤ := ⌊v.2 - u.2 + 1 / 2⌋
    have hn₁ : (n : ℝ) ≤ v.2 - u.2 + 1 / 2 := Int.floor_le _
    have hn₂ : v.2 - u.2 + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hNear : |u.2 + (n : ℝ) - v.2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [hn₂], by linarith only [hn₁]⟩
    have hπ' : X.projection (chart A (u.1, u.2 + (n : ℝ))) = X.projection (chart A v) := by
      rw [chart_add_int, projection_invariant, hπ]
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hπ'
    let x := chart A (0, u.2 + (n : ℝ))
    let y := chart A (0, v.2)
    have hAxis : dist x y ≤ translationLength X g / 2 := by
      let E := ThinPartUniformizingAction.nativeSL2 A.matrix
      change dist (E (ThinPartFermi.lift (translationLength X g) (0, u.2 + (n : ℝ))))
        (E (ThinPartFermi.lift (translationLength X g) (0, v.2))) ≤ _
      rw [E.dist_eq, ThinPartFermi.axis_distance, abs_mul, abs_of_pos A.positive]
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hNear A.positive.le
    have hRad₁ : dist (chart A v) ((k : ℍ ≃ᵢ ℍ) x) = |u.1| := by
      rw [← hk, (k : ℍ ≃ᵢ ℍ).dist_eq]
      exact radial_distance A u.1 (u.2 + (n : ℝ))
    have hRad₂ : dist (chart A v) y = |v.1| := radial_distance A v.1 v.2
    have hDisp : dist x ((k : ℍ ≃ᵢ ℍ) x) ≤ 2 * w + translationLength X g / 2 := by
      have h₁ := dist_triangle x y (chart A v)
      rw [dist_comm y (chart A v), hRad₂] at h₁
      have h₂ := dist_triangle x (chart A v) ((k : ℍ ≃ᵢ ℍ) x)
      linarith only [h₁, h₂, hAxis, hRad₁, hu, hv]
    have hk₁ : k = 1 := by
      by_contra hNontrivial
      exact (not_le_of_gt hWidth) ((systole_le_displacement X k hNontrivial x).trans hDisp)
    refine ⟨n, (chart A).injective ?_⟩
    simpa only [hk₁, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hk
  · rintro ⟨n, rfl⟩
    rw [chart_add_int, projection_invariant]

end Bolza.PaperSkeleton.MetricPants.SystolicCuffCylinder

#print axioms Bolza.PaperSkeleton.MetricPants.SystolicCuffCylinder.projection_eq_iff

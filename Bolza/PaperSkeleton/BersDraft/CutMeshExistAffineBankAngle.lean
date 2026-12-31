/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeStarRegion
public import Bolza.HyperbolicPolygons.Hexagon
import Bolza.ThinPartStarTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistAffineBankAngle

open Set HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartAngularFan
open CutMeshExistNativeStarRegion
open scoped UpperHalfPlane

private theorem affineScore_eq_offset (L : GeodesicLine) (x u : ℍ) (hx : x ∈ L.carrier) :
    affineScore L (coordinates u) =
      (2 * L.outward.1 + (L.outward.2.1 - L.outward.2.2) * (2 * x.re)) * (tangentOffset x u).1 +
      ((L.outward.2.1 - L.outward.2.2) * (2 * x.im)) * (tangentOffset x u).2 := by
  have hz : affineScore L (coordinates x) = 0 := (carrier_iff_equation L x).mp hx
  have he : affineScore L (coordinates u) - affineScore L (coordinates x) =
      (2 * L.outward.1 + (L.outward.2.1 - L.outward.2.2) * (2 * x.re)) * (tangentOffset x u).1 +
      ((L.outward.2.1 - L.outward.2.2) * (2 * x.im)) * (tangentOffset x u).2 := by
    unfold affineScore tangentOffset
    dsimp
    field_simp [x.im_ne_zero] <;> ring
  simpa only [hz, sub_zero] using he

private theorem normPos_of_signedScore (L : GeodesicLine) (x : ℍ) {d : ℝ} (hd : d ≠ 0) :
    let a := d * (2 * L.outward.1 + (L.outward.2.1 - L.outward.2.2) * (2 * x.re))
    let b := d * ((L.outward.2.1 - L.outward.2.2) * (2 * x.im))
    0 < a ^ 2 + b ^ 2 := by
  dsimp
  by_contra! h
  have ha : d * (2 * L.outward.1 + (L.outward.2.1 - L.outward.2.2) * (2 * x.re)) = 0 := by
    by_contra ha'
    exact (not_le_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha') (sq_nonneg _))) h
  have hb : d * ((L.outward.2.1 - L.outward.2.2) * (2 * x.im)) = 0 := by
    by_contra hb'
    exact (not_le_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb'))) h
  have he : L.outward.2.1 = L.outward.2.2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hd)).resolve_right
      (mul_ne_zero two_ne_zero x.im_ne_zero))
  have hzero : L.outward.1 = 0 := by
    have h' := (mul_eq_zero.mp ha).resolve_left hd
    rw [he, sub_self, zero_mul, add_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left two_ne_zero
  have hunit := L.unit
  change L.outward.1 * L.outward.1 + L.outward.2.1 * L.outward.2.1 -
    L.outward.2.2 * L.outward.2.2 = 1 at hunit
  rw [he, hzero, zero_mul, zero_add, sub_self] at hunit
  exact zero_ne_one hunit

/-- A signed affine score at a point of its wall is the inward
half-plane of the star theorem for the corresponding native unit normal. -/
theorem exists_starRegion_eq_affineBank (L : GeodesicLine) (x : ℍ) (hx : x ∈ L.carrier)
    (d : ℝ) (hd : d ≠ 0) :
    ∃ ν : Real.Angle, ∀ u : ℍ, u ∈ starRegion x (some ν) ↔ 0 ≤ d * affineScore L (coordinates u) := by
  let a := d * (2 * L.outward.1 + (L.outward.2.1 - L.outward.2.2) * (2 * x.re))
  let b := d * ((L.outward.2.1 - L.outward.2.2) * (2 * x.im))
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hn : 0 < a ^ 2 + b ^ 2 := normPos_of_signedScore L x hd
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hn.le
  have hu : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr.ne')]
  obtain ⟨ν, hν⟩ := ThinPartStarTransport.circleDirection_surjective_unit (a / r, b / r) hu
  have hcos : ν.cos = a / r := congrArg Prod.fst hν
  have hsin : ν.sin = b / r := congrArg Prod.snd hν
  refine ⟨ν, fun u => ?_⟩
  change (0 ≤ ν.cos * (tangentOffset x u).1 + ν.sin * (tangentOffset x u).2) ↔ _
  rw [hcos, hsin, affineScore_eq_offset L x u hx]
  have he : d * ((2 * L.outward.1 + (L.outward.2.1 - L.outward.2.2) * (2 * x.re)) *
      (tangentOffset x u).1 + ((L.outward.2.1 - L.outward.2.2) * (2 * x.im)) * (tangentOffset x u).2) =
      (a / r * (tangentOffset x u).1 + b / r * (tangentOffset x u).2) * r := by
    dsimp only [a, b]
    field_simp [hr.ne'] <;> ring
  rw [he]
  exact (mul_nonneg_iff_of_pos_right hr).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshExistAffineBankAngle

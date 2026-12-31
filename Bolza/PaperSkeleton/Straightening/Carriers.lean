/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsAxis
public import Bolza.PaperSkeleton.ClosedGeodesicsFinite
public import Bolza.PaperSkeleton.ClosedGeodesicsVertical
public import Bolza.PaperSkeleton.Straightening.VerticalGeometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.Carriers

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsFinite ClosedGeodesicsVertical
open ThinPartFermi ThinPartUniformizingAction VerticalGeometry
open scoped UpperHalfPlane MatrixGroups

variable {X : Surface} {g h : X.group}

def axisCarrier (a : AxisData X g) : Set ℍ := range (axisLift a)

/-- The canonical carrier, defined without choosing an axis matrix.
Only nonidentity elements are used in the crossing predicates. -/
def carrier (g : X.group) : Set ℍ :=
  {z | dist z ((g : ℍ ≃ᵢ ℍ) z) = translationLength X g}

def Crosses (g h : X.group) : Prop :=
  g ≠ 1 ∧ h ≠ 1 ∧ carrier g ≠ carrier h ∧ (carrier g ∩ carrier h).Nonempty

/-- Inverse coordinate on the axis, extended by the normalized log height off it. -/
def axisParameter (a : AxisData X g) (z : ℍ) : ℝ :=
  Real.log ((nativeSL2 a.matrix).symm z).im / translationLength X g

theorem axisParameter_axisLift (a : AxisData X g) (t : ℝ) :
    axisParameter a (axisLift a t) = t := by
  unfold axisParameter axisLift
  rw [IsometryEquiv.symm_apply_apply, (vertical_coordinates _ _).2, Real.log_exp,
    mul_div_cancel_left₀ _ a.positive.ne']

theorem axisLift_injective (a : AxisData X g) : Function.Injective (axisLift a) :=
  Function.LeftInverse.injective (axisParameter_axisLift a)

theorem mem_axisCarrier_iff (a : AxisData X g) (z : ℍ) :
    z ∈ axisCarrier a ↔ ((nativeSL2 a.matrix).symm z).re = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    unfold axisLift
    rw [IsometryEquiv.symm_apply_apply]
    exact (vertical_coordinates _ _).1
  · intro hz
    refine ⟨axisParameter a z, ?_⟩
    let e := nativeSL2 a.matrix
    apply e.symm.injective
    change e.symm (e (lift _ (0, axisParameter a z))) = e.symm z
    rw [e.symm_apply_apply]
    apply UpperHalfPlane.ext_re_im
    · exact (vertical_coordinates _ _).1.trans hz.symm
    · rw [(vertical_coordinates _ _).2]
      unfold axisParameter
      rw [mul_div_cancel₀ _ a.positive.ne', Real.exp_log (e.symm z).im_pos]

theorem axisCarrier_eq_carrier (a : AxisData X g) : axisCarrier a = carrier g := by
  ext z
  rw [mem_axisCarrier_iff]
  let e := nativeSL2 a.matrix
  have he : (g : ℍ ≃ᵢ ℍ) * e = e * nativeSL2 (periodMatrix (translationLength X g)) := by
    calc
      _ = e * (e⁻¹ * (g : ℍ ≃ᵢ ℍ) * e) := by group
      _ = _ := by rw [a.conjugacy]
  have hz := congrArg (fun f : ℍ ≃ᵢ ℍ => f (e.symm z)) he
  change (g : ℍ ≃ᵢ ℍ) (e (e.symm z)) =
    e (nativeSL2 (periodMatrix (translationLength X g)) (e.symm z)) at hz
  rw [e.apply_symm_apply] at hz
  change (e.symm z).re = 0 ↔ dist z ((g : ℍ ≃ᵢ ℍ) z) = translationLength X g
  rw [hz]
  have hd := e.dist_eq (e.symm z) (nativeSL2 (periodMatrix (translationLength X g)) (e.symm z))
  rw [e.apply_symm_apply] at hd
  rw [hd]
  exact (period_displacement_iff _ a.positive (e.symm z)).symm

theorem axisCarrier_eq (a b : AxisData X g) : axisCarrier a = axisCarrier b :=
  (axisCarrier_eq_carrier a).trans (axisCarrier_eq_carrier b).symm

theorem carrier_conj (k g : X.group) :
    carrier (k * g * k⁻¹) = (k : ℍ ≃ᵢ ℍ) '' carrier g := by
  have hlen : translationLength X (k * g * k⁻¹) = translationLength X g :=
    (translationLength_eq_of_isConj X (isConj_iff.mpr ⟨k, rfl⟩)).symm
  apply Set.ext
  intro z
  let e : ℍ ≃ᵢ ℍ := k
  let u := e.symm z
  have hu : e u = z := e.apply_symm_apply z
  have he : dist z (((k * g * k⁻¹ : X.group) : ℍ ≃ᵢ ℍ) z) =
      dist u ((g : ℍ ≃ᵢ ℍ) u) := by
    change dist z (e ((g : ℍ ≃ᵢ ℍ) u)) = _
    rw [← hu]
    exact e.dist_eq _ _
  constructor
  · intro hz
    exact ⟨u, by simpa only [carrier, mem_setOf_eq, he, hlen] using hz, hu⟩
  · rintro ⟨v, hv, rfl⟩
    change dist (e v) (e ((g : ℍ ≃ᵢ ℍ) (e.symm (e v)))) = _
    rw [e.symm_apply_apply, e.dist_eq, hlen]
    exact hv

theorem eq_of_two_axis_distances (a : AxisData X g) {s t v : ℝ} (hst : s ≠ t) (z : ℍ)
    (hs : dist z (axisLift a s) = dist (axisLift a v) (axisLift a s))
    (ht : dist z (axisLift a t) = dist (axisLift a v) (axisLift a t)) :
    z = axisLift a v := by
  let e := nativeSL2 a.matrix
  apply e.symm.injective
  change e.symm z = e.symm (e (lift _ (0, v)))
  rw [e.symm_apply_apply]
  have hcoord (x : ℝ) := vertical_coordinates (translationLength X g) x
  apply eq_of_two_vertical_distances _ _ _ _ (hcoord s).1 (hcoord t).1 (hcoord v).1
  · rw [(hcoord s).2, (hcoord t).2]
    exact fun he => hst (mul_left_cancel₀ a.positive.ne' (Real.exp_injective he))
  · rw [← e.dist_eq (e.symm z), ← e.dist_eq (lift (translationLength X g) (0, v)),
      e.apply_symm_apply]
    exact hs
  · rw [← e.dist_eq (e.symm z), ← e.dist_eq (lift (translationLength X g) (0, v)),
      e.apply_symm_apply]
    exact ht

theorem axisLift_eq_add_phase (a b : AxisData X g) :
    ∃ r : ℝ, ∀ t : ℝ, axisLift b t = axisLift a (t + r) := by
  have hmem : axisLift b 0 ∈ axisCarrier a := by
    rw [← axisCarrier_eq b a]
    exact mem_range_self 0
  obtain ⟨r, hr⟩ := hmem
  have h1 : axisLift a (r + 1) = axisLift b 1 := by
    rw [axisLift_add_one, hr, ← axisLift_add_one, zero_add]
  refine ⟨r, fun t => eq_of_two_axis_distances a (by linarith : r ≠ r + 1) _ ?_ ?_⟩
  · nth_rw 1 [hr]
    rw [axisLift_dist b, axisLift_dist a, show t + r - r = t - 0 by ring]
  · nth_rw 1 [h1]
    rw [axisLift_dist b, axisLift_dist a, show t + r - (r + 1) = t - 1 by ring]

end Bolza.PaperSkeleton.Straightening.Carriers

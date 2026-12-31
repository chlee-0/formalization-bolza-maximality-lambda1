/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRadialCoordinates
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSpliceDirection

open HyperbolicPolygons.Coordinates HyperellipticQuotientBranchAngle
open HyperellipticQuotientRadialCoordinates
open scoped UpperHalfPlane

/-- Unit vectors in the spacelike plane orthogonal to a unit timelike
vector are opposite when their Lorentz pairing is minus one. -/
theorem eq_neg_of_unit_pairing {p u v : Vec} (hp : form p p = -1)
    (hu : form u u = 1) (hv : form v v = 1)
    (hpu : form p u = 0) (hpv : form p v = 0) (huv : form u v = -1) :
    v = -u := by
  let n := normal p u
  have hpn : form p n = 0 := (form_comm _ _).trans (form_normal_left p u)
  have hun : form u n = 0 := (form_comm _ _).trans (form_normal_right p u)
  have hnu : form n u = 0 := form_normal_right p u
  have hn : form n n = 1 := by
    dsimp only [n]
    rw [form_normal_normal, hpu, hp, hu, zero_mul, neg_one_mul, zero_sub, neg_neg]
  have he := frame_expansion p u n v hp hu hn hpu hpn hun
  rw [hpv, neg_zero, zero_smul, zero_add, huv] at he
  have hsq := congrArg (fun x => form x x) he
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    hu, hv, hn, hun, hnu, neg_mul, one_mul, mul_one, mul_zero, zero_add, add_zero, neg_neg] at hsq
  have hzero : form n v = 0 := by
    have hproduct : form n v * form n v = 0 := by linarith only [hsq]
    exact (mul_eq_zero.mp hproduct).elim id id
  rw [hzero, zero_smul, add_zero, neg_one_smul] at he
  exact he

/-- At a distance-realizing splice with two nonzero legs the outgoing
direction is the negative of the incoming ray from the junction. -/
theorem radialDirection_eq_neg_of_dist_add {z u v : ℍ} (hu : u ≠ z) (hv : v ≠ z)
    (hd : dist u v = dist z u + dist z v) :
    radialDirection z v = -radialDirection z u :=
  eq_neg_of_unit_pairing (form_coord_self z) (radialDirection_unit z u hu)
    (radialDirection_unit z v hv) (radialDirection_orthogonal z u)
    (radialDirection_orthogonal z v) (radial_pairing_of_dist_add hu hv hd)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSpliceDirection

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Hexagon
public import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Corners
open scoped UpperHalfPlane
open Coordinates Lines Hexagon Real ThinPartTriangleDirections

def tangent (z p : ℍ) : Vec := coord p - cosh (dist z p) • coord z

theorem tangent_form (z p q : ℍ) :
    form (tangent z p) (tangent z q) =
      cosh (dist z p) * cosh (dist z q) - cosh (dist p q) := by
  unfold tangent
  simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    form_coord, dist_comm p z, dist_self, cosh_zero]
  ring

/-- Converts Buser's form on tangent representatives to the original
conformal metric used by the triangle-angle API. -/
theorem tangent_velocity_form (z p q : ℍ) :
    form (tangent z p) (tangent z q) =
      z.im^2 / (p.im * q.im) *
        ThinPartFermi.upperMetric z (velocity z p 0) (velocity z q 0) := by
  rw [tangent_form, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist',
    UpperHalfPlane.cosh_dist', velocity_endpoint, velocity_endpoint]
  dsimp [ThinPartFermi.upperMetric]
  field_simp [z.im_ne_zero, p.im_ne_zero, q.im_ne_zero]
  <;> ring

theorem corner_of_perpendicular (L M : GeodesicLine) {p q r : ℍ}
    (hp : p ∈ L.carrier) (hp' : p ∈ M.carrier) (hq : q ∈ L.carrier) (hr : r ∈ M.carrier)
    (horth : L.Perpendicular M) (hqne : p ≠ q) (hrne : p ≠ r) :
    corner p q r = π / 2 := by
  have ht := tangent_velocity_form p q r
  rw [tangent_form, perpendicular_cosh L M hp hp' hq hr horth, sub_self] at ht
  rw [outgoing_velocity p q, outgoing_velocity p r] at ht
  have hd : p.im ^ 2 / (q.im * r.im) ≠ 0 := by
    exact div_ne_zero (pow_ne_zero _ p.im_ne_zero) (mul_ne_zero q.im_ne_zero r.im_ne_zero)
  have hs : scale p q 0 / p.im ≠ 0 := by
    exact div_ne_zero (ne_of_gt (scale_pos p q hqne 0 (by norm_num))) p.im_ne_zero
  have hs' : scale p r 0 / p.im ≠ 0 := by
    exact div_ne_zero (ne_of_gt (scale_pos p r hrne 0 (by norm_num))) p.im_ne_zero
  have hmetric (a b : ℝ) (u v : ThinPartFermi.Plane) :
      ThinPartFermi.upperMetric p (a • u) (b • v) =
        a * b * ThinPartFermi.upperMetric p u v := by
    change (a*u.1*(b*v.1)+a*u.2*(b*v.2))/p.im^2 =
      a*b*((u.1*v.1+u.2*v.2)/p.im^2)
    ring
  rw [hmetric] at ht
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hd)).resolve_left
    (mul_ne_zero hs hs')
  rw [corner, hz, arccos_zero]

/-- At each of the six vertices the triangle API sees the actual angle π/2. -/
theorem hexagon_corner (H : RightAngledHexagon) (i : Fin 6) :
    corner (H.vertex (i + 1)) (H.vertex i) (H.vertex (i + 1 + 1)) = π / 2 := by
  have hn : (1 : Fin 6) ≠ 0 := by decide +kernel
  have h₁ : H.vertex (i + 1) ≠ H.vertex i := by
    intro he
    exact hn (add_left_cancel ((H.injective_vertex he).trans (add_zero i).symm))
  have h₂ : H.vertex (i + 1) ≠ H.vertex (i + 1 + 1) :=
    dist_pos.mp (H.length_pos (i + 1))
  exact corner_of_perpendicular (H.line i) (H.line (i + 1)) (H.end_mem i)
    (H.start_mem (i + 1)) (H.start_mem i) (H.end_mem (i + 1)) (H.right_angle i)
    h₁ h₂

end Bolza.HyperbolicPolygons.Corners

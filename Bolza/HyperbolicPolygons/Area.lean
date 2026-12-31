/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Corners
public import Bolza.ThinPartTriangleAngles

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Area
open scoped UpperHalfPlane BigOperators
open Coordinates Lines Hexagon Corners Real MeasureTheory
open ThinPartTriangleDirections ThinPartTriangleAngles
open ThinPartFanTriangles (triangle)
open ThinPartTriangleSquare (determinant triangle_compact)

def region (H : RightAngledHexagon) : Set ℍ :=
  ⋂ i, (H.line i).halfPlane

def fanIndex (i : Fin 4) : Fin 6 := i.castAdd 2 + 1

def fanTriangle (H : RightAngledHexagon) (i : Fin 4) : Set ℍ :=
  triangle (H.vertex 0) (H.vertex (fanIndex i)) (H.vertex (fanIndex i + 1))

def fanAngles (H : RightAngledHexagon) (i : Fin 4) : ℝ :=
  let p := H.vertex 0
  let q := H.vertex (fanIndex i)
  let r := H.vertex (fanIndex i + 1)
  corner p q r + corner q r p + corner r p q

theorem determinant_ne_of_line (L : GeodesicLine) {x p q : ℍ}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hpq : p ≠ q)
    (hx : form (coord x) L.outward < 0) : determinant x p q ≠ 0 := by
  let A := 2 * L.outward.1
  let B := L.outward.2.1 - L.outward.2.2
  let C := L.outward.2.1 + L.outward.2.2
  let Q (z : ℍ) := z.re^2 + z.im^2
  have hp' : A * p.re + B * Q p - C = 0 := (carrier_iff_equation L p).mp hp
  have hq' : A * q.re + B * Q q - C = 0 := (carrier_iff_equation L q).mp hq
  have hx' : A * x.re + B * Q x - C < 0 := by
    exact (form_coord_affine L.outward x) ▸ mul_neg_of_neg_of_pos hx
      (mul_pos (by norm_num) x.im_pos)
  have hxs : A * (x.re - p.re) + B * (Q x - Q p) < 0 := by nlinarith only [hp', hx']
  have hqs : A * (q.re - p.re) + B * (Q q - Q p) = 0 := by nlinarith only [hp', hq']
  rw [← determinant_cyclic x p q]
  intro hd
  change (q.re - p.re) * (Q x - Q p) - (Q q - Q p) * (x.re - p.re) = 0 at hd
  have h₁ : (q.re - p.re) * (A * (x.re - p.re) + B * (Q x - Q p)) = 0 := by
    linear_combination B * hd + (x.re - p.re) * hqs
  have h₂ : (Q q - Q p) * (A * (x.re - p.re) + B * (Q x - Q p)) = 0 := by
    linear_combination -A * hd + (Q x - Q p) * hqs
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (ne_of_lt hxs))
  have hQ := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (ne_of_lt hxs))
  exact hpq ((ThinPartNativeHalfspaces.coordinates_injective (Prod.ext hr hQ)).symm)

theorem fan_determinant_ne (H : RightAngledHexagon) (i : Fin 4) :
    determinant (H.vertex 0) (H.vertex (fanIndex i)) (H.vertex (fanIndex i + 1)) ≠ 0 := by
  have h₁ : (0 : Fin 6) ≠ fanIndex i := by fin_cases i <;> decide +kernel
  have h₂ : (0 : Fin 6) ≠ fanIndex i + 1 := by fin_cases i <;> decide +kernel
  exact determinant_ne_of_line (H.line (fanIndex i)) (H.start_mem _) (H.end_mem _)
    (dist_pos.mp (H.length_pos _)) (H.strict_side _ 0 h₁ h₂)

theorem fan_subset_region (H : RightAngledHexagon) (i : Fin 4) :
    fanTriangle H i ⊆ region H := by
  rintro z ⟨u,v,hu,hv,huv,hz⟩
  apply Set.mem_iInter.mpr
  intro j
  have hscore (k : Fin 6) :
      affineScore (H.line j) (ThinPartNativeHalfspaces.coordinates (H.vertex k)) ≤ 0 := by
    rw [score_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (H.vertex_in_halfPlane j k)
      (mul_nonneg (by norm_num) (H.vertex k).im_pos.le)
  have h := score_eq (H.line j) z
  rw [hz, score_affine_three] at h
  change form (coord z) (H.line j).outward ≤ 0
  have hheight : 0 < 2 * z.im := mul_pos (by norm_num) z.im_pos
  refine nonpos_of_mul_nonpos_left ?_ hheight
  rw [← h]
  exact add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hscore 0))
    (mul_nonpos_of_nonneg_of_nonpos hu (hscore (fanIndex i))))
    (mul_nonpos_of_nonneg_of_nonpos hv (hscore (fanIndex i + 1)))

/-- The outstanding polygon adapter for the existing triangle API. The four
triangles based at vertex zero must cover the intersection of the six
half-planes, overlap only in null sets, and partition the corner angles. -/
structure FourTriangleFan (H : RightAngledHexagon) : Prop where
  cover : region H = ⋃ i, fanTriangle H i
  disjoint_ae : Pairwise (fun i j => AEDisjoint (volume : Measure ℍ)
    (fanTriangle H i) (fanTriangle H j))
  split_angles : ∑ i : Fin 4, fanAngles H i =
    ∑ i : Fin 6, corner (H.vertex (i + 1)) (H.vertex i) (H.vertex (i + 1 + 1))

theorem fanTriangle_measure (H : RightAngledHexagon) (i : Fin 4) :
    ((volume : Measure ℍ) (fanTriangle H i)).toReal = π - fanAngles H i :=
  triangle_angle_area_unoriented _ _ _ (fan_determinant_ne H i)

/-- The actual volume of the half-plane intersection, once the polygon fan
has been connected to the existing triangle API. -/
theorem hexagon_area_eq_pi_of_fan (H : RightAngledHexagon) (h : FourTriangleFan H) :
    ((volume : Measure ℍ) (region H)).toReal = π := by
  have hcompact (i : Fin 4) : IsCompact (fanTriangle H i) := triangle_compact _ _ _
  have hμ := measure_iUnion₀ h.disjoint_ae
    (fun i => (hcompact i).measurableSet.nullMeasurableSet)
  rw [h.cover, hμ, tsum_fintype, ENNReal.toReal_sum (fun i _ => (hcompact i).measure_lt_top.ne)]
  simp only [fanTriangle_measure, Finset.sum_sub_distrib, h.split_angles, hexagon_corner,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Bolza.HyperbolicPolygons.Area

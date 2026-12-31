/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing
import Bolza.HyperbolicPolygons.FanCoverage

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.HexagonFaces
open scoped UpperHalfPlane
open Set HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open HyperbolicPolygons.FanCoordinates HyperbolicPants.Gluing
open ThinPartNativeHalfspaces (coordinates)

private def endWeight (i j : Fin 6) (a : ℝ) : ℝ :=
  if j = i + 1 then a else 0

private theorem endWeight_nonneg (i j : Fin 6) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ endWeight i j a := by
  unfold endWeight
  split <;> simp_all

private theorem endWeight_le (i j : Fin 6) {a : ℝ} (ha : 0 ≤ a) :
    endWeight i j a ≤ a := by
  unfold endWeight
  split <;> simp_all

private theorem weight_on_face (H : RightAngledHexagon) (i j : Fin 6) (a : ℝ)
    (ha : a * affineScore (H.line i) (coordinates (H.vertex j)) = 0) :
    a • coordinates (H.vertex j) =
      (a - endWeight i j a) • coordinates (H.vertex i) +
        endWeight i j a • coordinates (H.vertex (i + 1)) := by
  by_cases he : j = i + 1
  · simp [endWeight, he]
  by_cases hs : j = i
  · simp [endWeight, he, hs]
  have hz : a = 0 :=
    (mul_eq_zero.mp ha).resolve_right (vertex_score_neg H i j hs he).ne
  simp [hz, endWeight]

private theorem triangle_point_on_face (H : RightAngledHexagon) (i j : Fin 6)
    {z : ℍ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (hz : coordinates z =
      (1 - u - v) • coordinates (H.vertex 0) +
        u • coordinates (H.vertex j) + v • coordinates (H.vertex (j + 1)))
    (hs : affineScore (H.line i) (coordinates z) = 0) :
    z ∈ H.side i := by
  let a := 1 - u - v
  have ha : 0 ≤ a := by dsimp [a]; linarith
  rw [hz, score_affine_three] at hs
  change a * affineScore (H.line i) (coordinates (H.vertex 0)) +
    u * affineScore (H.line i) (coordinates (H.vertex j)) +
    v * affineScore (H.line i) (coordinates (H.vertex (j + 1))) = 0 at hs
  have ha' := mul_nonpos_of_nonneg_of_nonpos ha (vertex_score_nonpos H i 0)
  have hu' := mul_nonpos_of_nonneg_of_nonpos hu (vertex_score_nonpos H i j)
  have hv' := mul_nonpos_of_nonneg_of_nonpos hv (vertex_score_nonpos H i (j + 1))
  let t := endWeight i 0 a + endWeight i j u + endWeight i (j + 1) v
  have ht : 0 ≤ t := add_nonneg
    (add_nonneg (endWeight_nonneg i 0 ha) (endWeight_nonneg i j hu))
    (endWeight_nonneg i (j + 1) hv)
  have ht' : t ≤ 1 := by
    dsimp [t]
    linarith only [endWeight_le i 0 ha, endWeight_le i j hu, endWeight_le i (j + 1) hv,
      show a + u + v = 1 by dsimp [a]; ring]
  refine ⟨t, ht, ht', ?_⟩
  change coordinates z = (1 - t) • coordinates (H.vertex i) +
    t • coordinates (H.vertex (i + 1))
  change coordinates z = a • _ + u • _ + v • _ at hz
  rw [hz, weight_on_face H i 0 a (by linarith only [hs, ha', hu', hv']),
    weight_on_face H i j u (by linarith only [hs, ha', hu', hv']),
    weight_on_face H i (j + 1) v (by linarith only [hs, ha', hu', hv'])]
  apply Prod.ext <;>
    simp only [t, a, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- A labelled edge is the face of the closed hexagon on its supporting line. -/
theorem mem_side_iff (H : RightAngledHexagon) (i : Fin 6) (z : ℍ) :
    z ∈ H.side i ↔ z ∈ region H ∧ z ∈ (H.line i).carrier := by
  constructor
  · intro hz
    exact ⟨side_subset_region H i hz, H.side_subset_line i hz⟩
  · rintro ⟨hz, hline⟩
    rw [HyperbolicPolygons.FanCoverage.fan_cover] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨u, v, hu, hv, huv, he⟩ := hj
    exact triangle_point_on_face H i (fanIndex j) hu hv huv he (score_eq_zero _ hline)

end Bolza.HyperbolicPants.HexagonFaces

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasGeometry
public import Bolza.ThetaFamily.ReflectionNormal
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasSeamDistance

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPolygons.Area (region)
open ThinPartFanMeasure (spoke)
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces HyperbolicPants.Segments
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal ThetaFamily.DoubleAtlasGeometry

/-- Locate the minimizing crossing on the developed segment itself. -/
theorem exists_crossing_on_spoke (L : GeodesicLine) (p q : ℍ)
    (hp : p ∈ L.halfPlane) (hq : 0 ≤ form (coord q) L.outward) :
    ∃ w ∈ L.carrier, w ∈ spoke p q ∧ dist p w + dist w q = dist p q := by
  obtain ⟨f, h₀, h₁, hspoke, hd⟩ := exists_segment p q
  have hf : Continuous f := by
    let K : NNReal := ⟨dist p q, dist_nonneg⟩
    apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
    intro s t
    rw [hd]
    exact le_rfl
  let F := fun s : unitInterval => form (coord (f s)) L.outward
  have hF : Continuous F := (score_continuous L).comp hf
  have hz : (0 : ℝ) ∈ Icc (F 0) (F 1) := by
    change form (coord (f 0)) L.outward ≤ 0 ∧ 0 ≤ form (coord (f 1)) L.outward
    rw [h₀, h₁]
    exact ⟨hp, hq⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hF hz
  refine ⟨f s, hs, hspoke s, ?_⟩
  have hleft := hd 0 s
  have hright := hd s 1
  rw [h₀] at hleft
  rw [h₁] at hright
  rw [hleft, hright]
  change dist p q * |0 - (s : ℝ)| + dist p q * |(s : ℝ) - 1| = dist p q
  rw [zero_sub, abs_neg, abs_of_nonneg s.property.1, abs_of_nonpos (sub_nonpos.mpr s.property.2)]
  ring

/-- Endpoints in opposite closed half-planes have a carrier point on a
native minimizing segment. -/
theorem exists_crossing (L : GeodesicLine) (p q : ℍ) (hp : p ∈ L.halfPlane)
    (hq : 0 ≤ form (coord q) L.outward) :
    ∃ w ∈ L.carrier, dist p w + dist w q = dist p q := by
  obtain ⟨w, hw, _, hd⟩ := exists_crossing_on_spoke L p q hp hq
  exact ⟨w, hw, hd⟩

private theorem seam_upper (H : RightAngledHexagon) (i : Fin 3) (v : Piece H) {r : ℝ}
    (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (p q : Piece H) (hp : p.val ∈ ball v.val r) (hq : q.val ∈ ball v.val r)
    (hcross : ∀ w ∈ ball v.val (3*r), w ∈ (H.line (seamIndex i)).carrier →
      w ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val) → w ∈ region H) :
    dist (left H p) (right H q) ≤ dist p.val (reflect (H.line (seamIndex i)) q.val) := by
  let L := H.line (seamIndex i)
  let q' := reflect L q.val
  have hv' : reflect L v.val = v.val := reflect_fixed L hv
  have hq' : dist q' v.val < r := by
    change dist (reflect L q.val) v.val < r
    rw [← hv', (reflect L).dist_eq]
    exact hq
  have hsign : 0 ≤ form (coord q') L.outward := by
    change 0 ≤ form (coord (reflect L q.val)) L.outward
    rw [reflect_form]
    exact neg_nonneg.mpr (mem_iInter.mp q.property (seamIndex i))
  obtain ⟨w, hw, hwspoke, hsum⟩ := exists_crossing_on_spoke L p.val q'
    (mem_iInter.mp p.property (seamIndex i)) hsign
  have hp' : dist p.val v.val < r := hp
  have hwball : w ∈ ball v.val (3*r) := by
    change dist w v.val < 3*r
    have h₁ := dist_triangle w p.val v.val
    have h₂ := dist_triangle p.val v.val q'
    rw [dist_comm w p.val] at h₁
    rw [dist_comm v.val q'] at h₂
    linarith [dist_nonneg (x := w) (y := q')]
  have hwreg := hcross w hwball hw hwspoke
  let a : Piece H := ⟨w, hwreg⟩
  have ha : a ∈ seamSet H := mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨hwreg, hw⟩⟩
  calc
    _ ≤ dist (left H p) (left H a) + dist (left H a) (right H q) := dist_triangle _ _ _
    _ = dist p.val w + dist w q' := by
      rw [(left_isometry H).dist_eq, seam_identified H a ha, (right_isometry H).dist_eq]
      change dist p.val w + dist w q.val = _
      have he := (reflect L).dist_eq w q.val
      rw [reflect_fixed L hw] at he
      exact congrArg (fun d : ℝ => dist p.val w + d) he.symm
    _ = _ := hsum

/-- A seam crossing gives the reflected distance when the segment meets
the seam inside the hexagon and nearby points avoid the other seams. -/
theorem seam_cross_dist_of_near_region (H : RightAngledHexagon) (i : Fin 3)
    (v : Piece H) {r : ℝ} (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (p q : Piece H) (hp : p.val ∈ ball v.val r) (hq : q.val ∈ ball v.val r)
    (hcross : ∀ w ∈ ball v.val (3*r), w ∈ (H.line (seamIndex i)).carrier →
      w ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val) → w ∈ region H)
    (hseams : ∀ w ∈ ball v.val (3*r), ∀ j : Fin 3, j ≠ i → w ∉ H.side (seamIndex j)) :
    dist (left H p) (right H q) = dist p.val (reflect (H.line (seamIndex i)) q.val) := by
  let L := H.line (seamIndex i)
  have hup := seam_upper H i v hv p q hp hq hcross
  change dist (left H p) (right H q) ≤ dist p.val (reflect L q.val) at hup
  apply le_antisymm hup
  obtain ⟨w, hw⟩ := dist_across H p q
  have hwball : w.val.val ∈ ball v.val (3*r) := by
    have hq' : dist (reflect L q.val) v.val < r := by
      rw [← reflect_fixed L hv, (reflect L).dist_eq]
      exact hq
    have h₁ := dist_triangle w.val.val p.val v.val
    have h₂ := dist_triangle p.val v.val (reflect L q.val)
    have hp' : dist p.val v.val < r := hp
    change dist (left H p) (right H q) = dist p.val w.val.val + dist q.val w.val.val at hw
    change dist w.val.val v.val < 3*r
    rw [dist_comm w.val.val p.val] at h₁
    rw [dist_comm v.val (reflect L q.val)] at h₂
    linarith [dist_nonneg (x := q.val) (y := w.val.val)]
  obtain ⟨j, hj⟩ := mem_iUnion.mp w.property
  have hji : j = i := by
    by_contra h
    exact hseams w.val.val hwball j h hj
  have hz : w.val.val ∈ L.carrier := by
    simpa only [L, hji] using H.side_subset_line (seamIndex j) hj
  calc
    _ ≤ dist p.val w.val.val + dist w.val.val (reflect L q.val) := dist_triangle _ _ _
    _ = _ := by
      have he := (reflect L).dist_eq w.val.val q.val
      rw [reflect_fixed L hz] at he
      rw [he, dist_comm w.val.val q.val]
      exact hw.symm

/-- At an interior point of a seam, all the other side conditions stay
strict on the enlarged ball. -/
theorem seam_cross_dist (H : RightAngledHexagon) (i : Fin 3) (v : Piece H) {r : ℝ}
    (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (hr : ball v.val (3*r) ⊆ strictOff H {seamIndex i})
    (p q : Piece H) (hp : p.val ∈ ball v.val r) (hq : q.val ∈ ball v.val r) :
    dist (left H p) (right H q) = dist p.val (reflect (H.line (seamIndex i)) q.val) := by
  apply seam_cross_dist_of_near_region H i v hv p q hp hq
  · intro w hw hline _
    apply mem_region_of_strictOff H {seamIndex i} (hr hw)
    intro j hj
    obtain rfl := mem_singleton_iff.mp hj
    exact le_of_eq hline
  · intro w hw j hj
    apply not_mem_side_of_strict H
    exact hr hw (seamIndex j) (fun h => hj (seamIndex_injective (mem_singleton_iff.mp h)))

end Bolza.ThetaFamily.DoubleAtlasSeamDistance

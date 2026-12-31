/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialLocalWallCover
import Bolza.KYBall.NativeMarkedTrialFaceChart
import Bolza.KYBall.NativeKleinTestRectangle
import Bolza.KYBall.KleinAffineWallBox
import Bolza.KYBall.KleinAffineWallFlux
import Batteries.Tactic.OpenPrivate

/-! Transport a shared marked wall into the native chart of its reference tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedFaceTestBox

open GluedCurve Set
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedDeveloping (comparisonIsometry)
open NativeMarkedTrialTessellation (TileIndex tileIsometry)
open NativeMarkedTrialKleinCover (kleinOpenTile)
open NativeMarkedTrialLocalWallCover (Wall)
open NativeMarkedTrialFaceChart (tileChartIsometry)
open NativeKleinMetric (upperPoint coordinates_upperPoint)
open NativeKleinPatch (disk upperChart upperPoint_coordinates chart chart_target_subset
  coordinates_continuous coordinates_mem_disk)
open NativeKleinTestRectangle (center_mem_target open_test_image)
open HyperbolicPolygons.Coordinates (coord coord_time_pos)
open KleinOctagonMirrors (coordinates)
open OctagonTriangleInteriors (reflectedRegion)
open KleinAffineWallFlux (affine)

open private exists_step_in_ball from Bolza.KYBall.NativeMarkedTrialLocalWallCover
open private reflection_eq_mirror from Bolza.KYBall.NativeMarkedTrialFaceChart

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- Read the same lift in the original marking and in the reference tile chart. -/
def toOriginal (i : TileIndex) : ℍ ≃ᵢ ℍ :=
  ThinPartCayleySchwarz.reflection.trans (tileIsometry i)

theorem toOriginal_apply (i : TileIndex) (z : ℍ) :
    toOriginal i z = tileIsometry i (mirror z) := by
  change tileIsometry i (ThinPartCayleySchwarz.reflection z) = _
  rw [reflection_eq_mirror]

theorem chart_isometry_apply (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (i : TileIndex) (z : ℍ) :
    tileChartIsometry G F i z = comparisonIsometry G F (toOriginal i z) := rfl

private theorem moved_value_signs (w : Wall) (J : ℍ ≃ᵢ ℍ) {q : Plane} (hq : q ∈ disk) :
    let p := coordinates (J (upperPoint q))
    ((w.move J.symm).value q = 0 ↔ w.value p = 0) ∧
    (0 < (w.move J.symm).value q ↔ 0 < w.value p) ∧
    ((w.move J.symm).value q < 0 ↔ w.value p < 0) := by
  intro p
  have h := w.move_value J.symm (J (upperPoint q))
  rw [J.symm_apply_apply, coordinates_upperPoint hq] at h
  have hq' := coord_time_pos (upperPoint q)
  have hp' := coord_time_pos (J (upperPoint q))
  change (coord (upperPoint q)).2.2 * (w.move J.symm).value q =
    (coord (J (upperPoint q))).2.2 * w.value p at h
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hq₀
      rw [hq₀, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hp'.ne'
    · intro hp₀
      rw [hp₀, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hq'.ne'
  · calc
      0 < (w.move J.symm).value q ↔
          0 < (coord (upperPoint q)).2.2 * (w.move J.symm).value q :=
        (mul_pos_iff_of_pos_left hq').symm
      _ ↔ 0 < w.value p := by rw [h, mul_pos_iff_of_pos_left hp']
  · have hneg := congrArg (fun x : ℝ => -x) h
    change -((coord (upperPoint q)).2.2 * (w.move J.symm).value q) =
      -((coord (J (upperPoint q))).2.2 * w.value p) at hneg
    rw [← mul_neg, ← mul_neg] at hneg
    calc
      (w.move J.symm).value q < 0 ↔ 0 < -(w.move J.symm).value q := neg_pos.symm
      _ ↔ 0 < (coord (upperPoint q)).2.2 * -(w.move J.symm).value q :=
        (mul_pos_iff_of_pos_left hq').symm
      _ ↔ w.value p < 0 := by rw [hneg, mul_pos_iff_of_pos_left hp', neg_pos]

private theorem lift_mem_open_tile {i : TileIndex} {p : Plane} (hp : p ∈ kleinOpenTile i) :
    upperPoint p ∈ tileIsometry i '' reflectedRegion := by
  obtain ⟨z, hz, rfl⟩ := hp
  rwa [upperPoint_coordinates]

private theorem exists_positive_near (w : Wall) {p : Plane} {r : ℝ}
    (hr : 0 < r) (hzero : w.value p = 0) (hn : w.a ≠ 0 ∨ w.b ≠ 0) :
    ∃ q ∈ Metric.ball p r, 0 < w.value q := by
  obtain ⟨t, ht, hq⟩ := exists_step_in_ball p ((w.a,w.b) : Plane) hr
  have hs : 0 < w.a ^ 2 + w.b ^ 2 := by
    rcases hn with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  refine ⟨_, hq, ?_⟩
  change 0 < w.a * (p.1 + t * w.a) + w.b * (p.2 + t * w.b) + w.c
  have he : w.a * (p.1 + t * w.a) + w.b * (p.2 + t * w.b) + w.c =
      w.value p + t * (w.a ^ 2 + w.b ^ 2) := by unfold Wall.value; ring
  rw [he, hzero, zero_add]
  exact mul_pos ht hs

/-- A straight shared wall in the original Klein plane gives an affine
rectangle in the reference chart, with the reference tile on the right. -/
theorem exists_face_box (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (i j : TileIndex)
    (w : Wall) {p : Plane} {r : ℝ} (hr : 0 < r)
    (hd : Metric.ball p r ⊆ disk) (hzero : w.value p = 0) (hn : w.a ≠ 0 ∨ w.b ≠ 0)
    (hlocal : ∀ q ∈ Metric.ball p r,
      (0 < w.value q → q ∈ kleinOpenTile i) ∧ (w.value q < 0 → q ∈ kleinOpenTile j)) :
    let z := (toOriginal i).symm (upperPoint p)
    let o := coordinates z
    let C := chart G (tileChartIsometry G F i) z
    ∃ (M : Plane ≃L[ℝ] Plane) (s : ℝ), 0 < s ∧
      affine M o '' Icc ((-s,-s) : Plane) (s,s) ⊆ C.target ∧
      IsOpen (C.symm '' (affine M o '' (Ioo (-s) s ×ˢ Ioo (-s) s))) ∧
      G.projection (comparisonIsometry G F (upperPoint p)) ∈
        C.symm '' (affine M o '' (Ioo (-s) s ×ˢ Ioo (-s) s)) ∧
      (∀ q ∈ affine M o '' (Ioo (-s) (0 : ℝ) ×ˢ Ioo (-s) s),
        tileIsometry i (mirror (upperPoint q)) ∈ tileIsometry j '' reflectedRegion) ∧
      (∀ q ∈ affine M o '' (Ioo (0 : ℝ) s ×ˢ Ioo (-s) s),
        mirror (upperPoint q) ∈ reflectedRegion) := by
  intro z o C
  let J := toOriginal i
  let moved := w.move J.symm
  let I := tileChartIsometry G F i
  have hp : p ∈ disk := hd (Metric.mem_ball_self hr)
  have hJz : J z = upperPoint p := J.apply_symm_apply _
  have ho : o ∈ disk := coordinates_mem_disk z
  have hOriginal : coordinates (J (upperPoint o)) = p := by
    change coordinates (J (upperPoint (coordinates z))) = _
    rw [upperPoint_coordinates, hJz, coordinates_upperPoint hp]
  have hz : moved.value o = 0 := (moved_value_signs w J ho).1.mpr
    (by rw [hOriginal, hzero])
  obtain ⟨x, hx, hxpos⟩ := exists_positive_near w hr hzero hn
  let qPositive := coordinates (J.symm (upperPoint x))
  have hqPositive : qPositive ∈ disk := coordinates_mem_disk _
  have hx' : coordinates (J (upperPoint qPositive)) = x := by
    dsimp [qPositive]
    rw [upperPoint_coordinates, J.apply_symm_apply, coordinates_upperPoint (hd hx)]
  have hpos : 0 < moved.value qPositive :=
    (moved_value_signs w J hqPositive).2.1.mpr (by rwa [hx'])
  have hmoved : moved.a ≠ 0 ∨ moved.b ≠ 0 := by
    by_contra! h
    simp only [Wall.value, h.1, h.2, zero_mul, add_zero, zero_add] at hz hpos
    exact hpos.ne' hz
  let pre : Set ℍ := (coordinates ∘ J) ⁻¹' Metric.ball p r
  let V : Set Plane := upperChart '' pre
  have hpre : IsOpen pre := Metric.isOpen_ball.preimage (coordinates_continuous.comp J.continuous)
  have hV : IsOpen V := upperChart.isOpen_image_of_subset_source hpre (subset_univ _)
  have hoV : o ∈ V := ⟨z, by
    change coordinates (J z) ∈ Metric.ball p r
    rw [hJz, coordinates_upperPoint hp]
    exact Metric.mem_ball_self hr, rfl⟩
  have hDest {q : Plane} (hq : q ∈ V) : coordinates (J (upperPoint q)) ∈ Metric.ball p r := by
    obtain ⟨y, hy, rfl⟩ := hq
    change coordinates (J (upperPoint (coordinates y))) ∈ _
    rwa [upperPoint_coordinates]
  obtain ⟨s, hs, hBox⟩ := KleinAffineWallBox.exists_box moved.a moved.b hmoved
    (C.open_target.inter hV) ⟨center_mem_target G I z, hoV⟩
  let M := KleinAffineWallBox.axes moved.a moved.b hmoved
  let B := affine M o
  have hRect : B '' Icc ((-s,-s) : Plane) (s,s) ⊆ C.target ∩ V := hBox
  have hOpening : IsOpen (B '' (Ioo (-s) s ×ˢ Ioo (-s) s)) := by
    let E := M.toHomeomorph.trans (Homeomorph.addRight o)
    change IsOpen (E '' (Ioo (-s) s ×ˢ Ioo (-s) s))
    exact E.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hIn : o ∈ B '' (Ioo (-s) s ×ˢ Ioo (-s) s) := by
    exact ⟨0, ⟨⟨neg_lt_zero.mpr hs, hs⟩, ⟨neg_lt_zero.mpr hs, hs⟩⟩, by simp [B, affine]⟩
  obtain ⟨hOpen, hMem⟩ := open_test_image G I z hOpening
    (fun q hq => (hRect ((image_mono KleinWallBranchGerms.open_subset_closed) hq)).1) hIn
  rw [chart_isometry_apply G F, hJz] at hMem
  have hn₂ : 0 < moved.a ^ 2 + moved.b ^ 2 := by
    rcases hmoved with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hVal (q : Plane) : moved.value (B q) = (moved.a ^ 2 + moved.b ^ 2) * q.1 :=
    KleinAffineWallBox.value_axes moved.a moved.b moved.c hmoved (p := o) hz q
  have hRead (q : Plane) (hq : q ∈ Icc ((-s,-s) : Plane) (s,s)) :
      let x := coordinates (J (upperPoint (B q)))
      x ∈ Metric.ball p r ∧
      (0 < moved.value (B q) ↔ 0 < w.value x) ∧
      (moved.value (B q) < 0 ↔ w.value x < 0) := by
    have hh := hRect ⟨q, hq, rfl⟩
    exact ⟨hDest hh.2, (moved_value_signs w J (chart_target_subset G I z hh.1)).2⟩
  refine ⟨M, s, hs, fun _ hq => (hRect hq).1, hOpen, hMem, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ Icc ((-s,-s) : Plane) (s,s) :=
      ⟨⟨hq.1.1.le, hq.2.1.le⟩, ⟨hq.1.2.le.trans hs.le, hq.2.2.le⟩⟩
    obtain ⟨hb, _, hsign⟩ := hRead q hq'
    have hneg : moved.value (B q) < 0 := by
      rw [hVal]
      exact mul_neg_of_pos_of_neg hn₂ hq.1.2
    have h := lift_mem_open_tile ((hlocal _ hb).2 (hsign.mp hneg))
    rw [upperPoint_coordinates, toOriginal_apply] at h
    exact h
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ Icc ((-s,-s) : Plane) (s,s) :=
      ⟨⟨(neg_nonpos.mpr hs.le).trans hq.1.1.le, hq.2.1.le⟩, ⟨hq.1.2.le, hq.2.2.le⟩⟩
    obtain ⟨hb, hsign, _⟩ := hRead q hq'
    have hpos' : 0 < moved.value (B q) := by
      rw [hVal]
      exact mul_pos hn₂ hq.1.1
    have h := lift_mem_open_tile ((hlocal _ hb).1 (hsign.mp hpos'))
    rw [upperPoint_coordinates, toOriginal_apply] at h
    obtain ⟨y, hy, he⟩ := h
    exact (tileIsometry i).injective he ▸ hy

end Bolza.KYBall.NativeMarkedFaceTestBox

#print axioms Bolza.KYBall.NativeMarkedFaceTestBox.exists_face_box

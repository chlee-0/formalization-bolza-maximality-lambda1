/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialLocalWallCover
import Bolza.KYBall.NativeMarkedTrialTileRigidity
import Bolza.KYBall.NativeMarkedTrialC1
import Batteries.Tactic.OpenPrivate

/-! A local straight shared wall determines the actual relative tile reflection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedLocalFaceRigidity

open Set
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialTessellation (TileIndex tile tileIsometry disjoint_openTiles)
open NativeMarkedTrialSideRigidity (Face faceReflection)
open NativeMarkedTrialKleinCover (kleinTile)
open NativeMarkedTrialLocalWallCover (Wall)
open NativeKleinMetric (upperPoint coordinates_upperPoint)
open NativeKleinPatch (disk upperPoint_coordinates)
open NativeMarkedTrialC1 (tileLabel_action)

open private exists_step_in_ball from Bolza.KYBall.NativeMarkedTrialLocalWallCover

private theorem lift_mem_tile {i : TileIndex} {p : Plane} (hp : p ∈ kleinTile i) :
    upperPoint p ∈ tile i := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [upperPoint_coordinates]
  exact hz

/-- Use a nonzero tangent step in the local wall to supply both overlap
points required by marked face rigidity. -/
theorem relative_face_of_opposite_tiles (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    {i j : TileIndex} (hij : i ≠ j) (w : Wall) {p : Plane} {r : ℝ} (hr : 0 < r)
    (hd : Metric.ball p r ⊆ disk) (hzero : w.value p = 0) (hn : w.a ≠ 0 ∨ w.b ≠ 0)
    (hlocal : ∀ q ∈ Metric.ball p r,
      (q ∈ kleinTile i ↔ 0 ≤ w.value q) ∧ (q ∈ kleinTile j ↔ w.value q ≤ 0)) :
    ∃ face : Face, (tileIsometry i)⁻¹ * tileIsometry j = faceReflection face := by
  let v : Plane := (-w.b, w.a)
  obtain ⟨t, ht, hq⟩ := exists_step_in_ball p v hr
  let q := p + t • v
  have hqne : q ≠ p := by
    intro he
    have ha := congrArg Prod.snd he
    have hb := congrArg Prod.fst he
    change p.2 + t * w.a = p.2 at ha
    change p.1 + t * (-w.b) = p.1 at hb
    have ha' : t * w.a = 0 := by linarith
    have hb' : t * (-w.b) = 0 := by linarith
    exact hn.elim (fun h => h ((mul_eq_zero.mp ha').resolve_left ht.ne'))
      (fun h => h (neg_eq_zero.mp ((mul_eq_zero.mp hb').resolve_left ht.ne')))
  have hwq : w.value q = 0 := by
    have he : w.value q = w.value p := by
      change w.a * (p.1 + t * (-w.b)) + w.b * (p.2 + t * w.a) + w.c =
        w.a * p.1 + w.b * p.2 + w.c
      ring
    exact he.trans hzero
  have hpm := hlocal p (Metric.mem_ball_self hr)
  have hqm := hlocal q hq
  have hpp : upperPoint p ∈ tile i ∩ tile j :=
    ⟨lift_mem_tile (hpm.1.mpr hzero.ge), lift_mem_tile (hpm.2.mpr hzero.le)⟩
  have hqq : upperPoint q ∈ tile i ∩ tile j :=
    ⟨lift_mem_tile (hqm.1.mpr hwq.ge), lift_mem_tile (hqm.2.mpr hwq.le)⟩
  have hne : upperPoint p ≠ upperPoint q := by
    intro he
    apply hqne
    have h := congrArg KleinOctagonMirrors.coordinates he
    rw [coordinates_upperPoint (hd (Metric.mem_ball_self hr)), coordinates_upperPoint (hd hq)] at h
    exact h.symm
  obtain ⟨_, face, _, _, hrel⟩ := NativeMarkedTrialTileRigidity.shared_face G F hc hm
    hne (disjoint_openTiles hij) hpp hqq (tileLabel_action G F hc hm i) (tileLabel_action G F hc hm j)
  exact ⟨face, hrel⟩

end Bolza.KYBall.NativeMarkedLocalFaceRigidity

#print axioms Bolza.KYBall.NativeMarkedLocalFaceRigidity.relative_face_of_opposite_tiles

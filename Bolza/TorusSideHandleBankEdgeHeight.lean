/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotHeight
public import Bolza.HyperbolicPolygons.Hexagon
import all Bolza.PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints
import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankEdgeHeight

open Set HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open PaperSkeleton.BersDraft.CutMeshExistSlotHeight
open PaperSkeleton.BersDraft.CutMeshExistSlotHalves
open PaperSkeleton.BersDraft.CutMeshSameLiftBaseEndpoints (cuff_line_has_direction)
open ThinPartNativeHalfspaces
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

/-- The edge height and the defining score of a wall through
the two distinct endpoints differ by a nonzero scalar. -/
theorem edgeHeight_eq_mul_score (L : GeodesicLine) {x y : ℍ} (hne : x ≠ y)
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ p : Plane, edgeHeight x y p = k * affineScore L p := by
  let A := 2 * L.outward.1
  let B := L.outward.2.1 - L.outward.2.2
  let dx := (coordinates y).1 - (coordinates x).1
  let dy := (coordinates y).2 - (coordinates x).2
  have hs (p : Plane) : affineScore L p =
      A * (p.1 - (coordinates x).1) + B * (p.2 - (coordinates x).2) := by
    have h : affineScore L (coordinates x) = 0 := (carrier_iff_equation L x).mp hx
    unfold affineScore at h ⊢
    dsimp [A, B]
    linear_combination h
  have hrel : A * dx + B * dy = 0 := (hs (coordinates y)).symm.trans ((carrier_iff_equation L y).mp hy)
  have hn : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra! h
    exact hne (coordinates_injective (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm))
  rcases cuff_line_has_direction L with ha | hb
  · change A ≠ 0 at ha
    have hd : dy ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at hrel
      exact (hn.resolve_right (fun hne => hne h)) ((mul_eq_zero.mp hrel).resolve_left ha)
    refine ⟨-dy / A, div_ne_zero (neg_ne_zero.mpr hd) ha, fun p => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ha, hs]
    change (dx * (p.2 - (coordinates x).2) - dy * (p.1 - (coordinates x).1)) * A =
      -dy * (A * (p.1 - (coordinates x).1) + B * (p.2 - (coordinates x).2))
    linear_combination (p.2 - (coordinates x).2) * hrel
  · change B ≠ 0 at hb
    have hd : dx ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_add] at hrel
      exact (hn.resolve_left (fun hne => hne h)) ((mul_eq_zero.mp hrel).resolve_left hb)
    refine ⟨dx / B, div_ne_zero hd hb, fun p => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hb, hs]
    change (dx * (p.2 - (coordinates x).2) - dy * (p.1 - (coordinates x).1)) * B =
      dx * (A * (p.1 - (coordinates x).1) + B * (p.2 - (coordinates x).2))
    linear_combination - (p.1 - (coordinates x).1) * hrel

/-- The signed-score half-plane is one of the two closed halves
used by the indexed edge counter. -/
theorem exists_edgeHeight_half_of_signed_score (L : GeodesicLine) {x y : ℍ} (hne : x ≠ y)
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) {d : ℝ} (hd : d ≠ 0) :
    ∃ b : Bool, ∀ u : ℍ, 0 ≤ d * affineScore L (coordinates u) ↔
      u ∈ closedHalf (edgeHeight x y ∘ coordinates) b := by
  obtain ⟨k, hk, hheight⟩ := edgeHeight_eq_mul_score L hne hx hy
  have he (u : ℍ) : edgeHeight x y (coordinates u) =
      (k / d) * (d * affineScore L (coordinates u)) := by
    rw [hheight, ← mul_assoc, div_mul_cancel₀ _ hd]
  have hkd : k / d ≠ 0 := div_ne_zero hk hd
  rcases lt_or_gt_of_ne hkd with h | h
  · refine ⟨false, fun u => ?_⟩
    change (0 ≤ d * affineScore L (coordinates u)) ↔ edgeHeight x y (coordinates u) ≤ 0
    rw [he]
    constructor
    · exact mul_nonpos_of_nonpos_of_nonneg h.le
    · intro hu
      by_contra hnot
      exact (not_lt_of_ge hu) (mul_pos_of_neg_of_neg h (lt_of_not_ge hnot))
  · refine ⟨true, fun u => ?_⟩
    change (0 ≤ d * affineScore L (coordinates u)) ↔ 0 ≤ edgeHeight x y (coordinates u)
    rw [he]
    exact (mul_nonneg_iff_of_pos_left h).symm

end Bolza.TorusSideHandleBankEdgeHeight

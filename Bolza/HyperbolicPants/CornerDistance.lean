/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.CornerDistance
open Set Real
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open Gluing

/-- A perpendicular foot minimizes distance from the other axis.
This is the right-triangle identity in the corner's Lorentz frame. -/
theorem dist_le_of_perpendicular (L M : GeodesicLine) {v p z : ℍ}
    (hvL : v ∈ L.carrier) (hvM : v ∈ M.carrier) (hp : p ∈ L.carrier) (hz : z ∈ M.carrier)
    (horth : L.Perpendicular M) : dist p v ≤ dist p z := by
  have he := endpoint_expansion L M hvL hvM hp horth
  have hf := congrArg (fun w => form w (coord z)) he
  have hz' : form M.outward (coord z) = 0 := (form_comm _ _).trans hz
  change form (coord p) (coord z) =
    form (cosh (dist v p) • coord v + form M.outward (coord p) • M.outward) (coord z) at hf
  rw [form_add_left, form_smul_left, form_smul_left, hz', mul_zero, add_zero,
    form_coord, form_coord] at hf
  have hmul : cosh (dist v p) ≤ cosh (dist v p) * cosh (dist v z) :=
    le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)
  rw [dist_comm p v]
  apply (cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
  linarith

/-- A vertex belongs to just the seams incident to that vertex. -/
theorem vertex_not_mem_side (H : RightAngledHexagon) {v j : Fin 6}
    (h₁ : v ≠ j) (h₂ : v ≠ j + 1) : H.vertex v ∉ H.side j := by
  intro h
  exact (ne_of_lt (H.strict_side j v h₁ h₂)) (H.side_subset_line j h)

/-- In a neighbourhood of a corner, a pair of points on opposite
copies of the cuff minimizes distance through the shared perpendicular foot.
The other seams stay a positive distance from the foot. -/
theorem corner_glued_dist (H : RightAngledHexagon) (j : Fin 3) (k : Fin 6) (v : Piece H)
    (hv : v.val ∈ H.side (seamIndex j)) (hvL : v.val ∈ (H.line k).carrier)
    (horth : (H.line k).Perpendicular (H.line (seamIndex j)))
    (hother : ∀ i : Fin 3, i ≠ j → v.val ∉ H.side (seamIndex i)) :
    ∃ ε > 0, ∀ p q : Piece H, p.val ∈ (H.line k).carrier →
      q.val ∈ (H.line k).carrier → dist p v < ε → dist q v < ε →
      dist (left H p) (right H q) = dist p v + dist q v := by
  let others : Set ℍ := ⋃ i : {i : Fin 3 // i ≠ j}, H.side (seamIndex i.val)
  have hc : IsCompact others := isCompact_iUnion fun _ => ThinPartFanMeasure.spoke_compact _ _
  have hv' : v.val ∈ othersᶜ := by
    change v.val ∉ others
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hother i.val i.property hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl v.val hv'
  refine ⟨r / 3, by positivity, ?_⟩
  intro p q hp hq hpv hqv
  have hvs : v ∈ seamSet H := mem_iUnion.mpr ⟨j, hv⟩
  have hup : dist (left H p) (right H q) ≤ dist p v + dist q v := by
    calc
      _ ≤ dist (left H p) (left H v) + dist (left H v) (right H q) := dist_triangle _ _ _
      _ = _ := by
        rw [(left_isometry H).dist_eq, seam_identified H v hvs, (right_isometry H).dist_eq,
          dist_comm v q]
  refine le_antisymm hup ?_
  obtain ⟨w, hw⟩ := dist_across H p q
  rw [hw]
  have hws : w.val.val ∈ seams H := w.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hws
  by_cases hij : i = j
  · subst i
    have hvM := H.side_subset_line _ hv
    have hwM := H.side_subset_line _ hi
    exact add_le_add (dist_le_of_perpendicular _ _ hvL hvM hp hwM horth)
      (dist_le_of_perpendicular _ _ hvL hvM hq hwM horth)
  · have hfar : r ≤ dist w.val v := by
      apply le_of_not_gt
      intro h
      have hin : w.val.val ∈ others := mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩
      exact hball (Metric.mem_ball.mpr h) hin
    have ht := dist_triangle w.val p v
    rw [dist_comm w.val p] at ht
    linarith [show 0 ≤ dist q w.val from dist_nonneg]

end Bolza.HyperbolicPants.CornerDistance

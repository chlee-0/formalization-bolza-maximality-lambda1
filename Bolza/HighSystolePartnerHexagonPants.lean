/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HighSystolePartnerHexagonDistance
public import Bolza.HyperbolicPolygons.Uniqueness
public import Bolza.ThetaFamily.DoubleCuffCoverage
public import Bolza.ThetaFamily.CuffCircle
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.HighSystolePartnerHexagonPants

open Set HyperbolicPolygons.Hexagon HyperbolicPolygons.Uniqueness HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage
open HighSystolePartnerHexagonDistance

private theorem cuffIndex_next (i : Fin 3) : cuffIndex i + 2 = cuffIndex (i + 1) := by
  fin_cases i <;> rfl

private theorem cuffIndex_last (i : Fin 3) : cuffIndex i + 4 = cuffIndex (i + 2) := by
  fin_cases i <;> rfl

theorem rotate_cuff_lengths (H : RightAngledHexagon) (i : Fin 3) :
    (rotate H (cuffIndex i)).length 0 = H.length (cuffIndex i) ∧
    (rotate H (cuffIndex i)).length 2 = H.length (cuffIndex (i + 1)) ∧
    (rotate H (cuffIndex i)).length 4 = H.length (cuffIndex (i + 2)) := by
  simp only [rotate_length, add_zero, cuffIndex_next, cuffIndex_last, and_self]

private theorem seam_le_dist_piece (H : RightAngledHexagon) (i : Fin 3)
    (p q : Piece H) (hp : p.val ∈ H.side (cuffIndex i))
    (hq : q.val ∈ H.side (cuffIndex (i + 1))) :
    (rotate H (cuffIndex i)).length 1 ≤ dist p q := by
  have hp' : p.val ∈ ((rotate H (cuffIndex i)).line 0).carrier := by
    change p.val ∈ (H.line (cuffIndex i + 0)).carrier
    simpa only [add_zero] using H.side_subset_line _ hp
  have hq' : q.val ∈ ((rotate H (cuffIndex i)).line 2).carrier := by
    change q.val ∈ (H.line (cuffIndex i + 2)).carrier
    rw [cuffIndex_next]
    exact H.side_subset_line _ hq
  exact seam_le_dist _ hp' hq'

private theorem dist_le_across (H : RightAngledHexagon) (p q : Piece H) :
    dist p q ≤ dist (left H p) (right H q) := by
  obtain ⟨z, hz⟩ := dist_across H p q
  rw [hz, dist_comm q z.val]
  exact dist_triangle p z.val q

/-- The marked seam gives a lower bound for the pants distance between
any points of the two whole cuffs. The copies may lie in either hexagon. -/
theorem seam_le_dist_cuffs (H : RightAngledHexagon) (i : Fin 3)
    {x y : Pants H} (hx : x ∈ range (cuffParam H i))
    (hy : y ∈ range (cuffParam H (i + 1))) :
    (rotate H (cuffIndex i)).length 1 ≤ dist x y := by
  rw [cuffParam_range, cuff_range_pieces] at hx hy
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    rcases hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [(left_isometry H).dist_eq]
    exact seam_le_dist_piece H i p q hp hq
  · exact (seam_le_dist_piece H i p q hp hq).trans (dist_le_across H p q)
  · have h := dist_le_across H q p
    rw [dist_comm q p, dist_comm (left H q)] at h
    exact (seam_le_dist_piece H i p q hp hq).trans h
  · rw [(right_isometry H).dist_eq]
    exact seam_le_dist_piece H i p q hp hq

end Bolza.HighSystolePartnerHexagonPants

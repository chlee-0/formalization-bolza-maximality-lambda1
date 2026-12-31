/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts
public import Bolza.PaperSkeleton.MetricPants.SignedCuffWalkArc
import Bolza.PaperSkeleton.MetricPants.ActualSideGluingEdges
import Bolza.PaperSkeleton.MetricPants.AlternatingSixEdges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCuffArcs

open scoped UpperHalfPlane
open Set PaperSkeleton.Model PaperSkeleton.Theta
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffPath
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualHexagons
open PaperSkeleton.MetricPants.ActualHexagonsFrontier
open PaperSkeleton.MetricPants.ActualHexagonsWalk
open PaperSkeleton.MetricPants.ActualSideGluingEdges
open PaperSkeleton.MetricPants.ActualSideGluingMotion
open PaperSkeleton.MetricPants.AlternatingSixEdges
open PaperSkeleton.MetricPants.LabelledSeamWalk
open PaperSkeleton.MetricPants.SeamChamberOrbits (chamber)
open PaperSkeleton.MetricPants.SignedCuffArcLengths
open PaperSkeleton.MetricPants.SignedCuffPeriodCut
open PaperSkeleton.MetricPants.SignedCuffWalkArc
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeMarkedCuts
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence (sheet)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}
variable {I : CutInputs D b} {w : ℍ} {side : Fin 3 → Bool}

private theorem walk_dist
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) (u : unitInterval) :
    dist (G.cyclic.located.walk.path (cuffIndex j) u) (G.hexagon.vertex (cuffIndex j)) =
      l.val (I.q j).val.1 * |I.t j - (if side j then I.s j + 1 else I.s j)| * u.val := by
  let L := G.cyclic.located
  rw [G.vertex_eq]
  change dist (L.walk.edge (cuffIndex j) u).val (L.walk.edge (cuffIndex j) 0).val = _
  rw [L.cuff_eq]
  let g : ℍ ≃ᵢ ℍ := (L.cuffDeck j).val
  change dist (g (PaperSkeleton.MetricPants.CutCollarLift.rawPoint (I.T (I.q j)) 0
      (cuffWalkParameter (I.s j) (I.t j) (side j) u)))
    (g (PaperSkeleton.MetricPants.CutCollarLift.rawPoint (I.T (I.q j)) 0
      (cuffWalkParameter (I.s j) (I.t j) (side j) 0))) = _
  rw [g.dist_eq, rawPoint_zero_eq_cuffPoint, rawPoint_zero_eq_cuffPoint, distance_cuffPoint]
  have ha : cuffWalkParameter (I.s j) (I.t j) (side j) u -
      cuffWalkParameter (I.s j) (I.t j) (side j) 0 =
        (I.t j - (if side j then I.s j + 1 else I.s j)) * u.val := by
    simp only [cuffWalkParameter, show (0 : unitInterval).val = 0 from rfl,
      sub_zero, one_mul, zero_mul, add_zero]
    ring
  rw [ha, abs_mul, abs_of_nonneg u.property.1, mul_assoc]

theorem arc_half_period (P : CutPants I) (j : Fin 3) : I.t j = I.s j + 1 / 2 := by
  have h := walk_dist P.G₀ j 1
  rw [P.G₀.cyclic.located.path_end, ← P.G₀.vertex_eq, dist_comm,
    ← RightAngledHexagon.length, P.length₀] at h
  simp only [show (1 : unitInterval).val = 1 from rfl, mul_one] at h
  have hL := l.property (I.q j).val.1
  have hd : |I.t j - (if P.side₀ j then I.s j + 1 else I.s j)| = 1 / 2 := by
    apply mul_left_cancel₀ hL.ne'
    calc
      _ = l.val (I.q j).val.1 / 2 := h.symm
      _ = _ := by ring
  cases hs : P.side₀ j
  · simp only [hs, Bool.false_eq_true, if_false, abs_of_pos (sub_pos.mpr (I.hst j))] at hd
    linarith only [hd]
  · simp only [hs, if_true, abs_of_neg (sub_neg.mpr (I.hts j))] at hd
    linarith only [hd]

/-- An arclength coordinate on a Fermi cuff arc. The negative arc starts at
the next period of the initial foot, so it uses the same parameter modulo one. -/
theorem cutMap_cuff_half
    (G : ChamberHexagon (chamber I.S w) I.q I.T I.S I.s I.t side)
    (j : Fin 3) (hhalf : I.t j = I.s j + 1 / 2)
    (u : unitInterval) (p : Piece G.hexagon)
    (hp : p.val ∈ G.hexagon.side (cuffIndex j))
    (hd : dist p.val (G.hexagon.vertex (cuffIndex j)) = l.val (I.q j).val.1 / 2 * u.val) :
    cutMap w G p = boundaryAt (I.T (I.q j))
      (I.s j + angularSign (side j) * (u.val / 2)) := by
  rw [side_range G I.hst I.hts I.he] at hp
  obtain ⟨v, hv⟩ := hp
  have ha : |I.t j - (if side j then I.s j + 1 else I.s j)| = 1 / 2 := by
    cases side j
    · have hz : I.t j - I.s j = 1 / 2 := by linarith only [hhalf]
      change |I.t j - I.s j| = 1 / 2
      rw [hz, abs_of_nonneg (by norm_num)]
    · have hz : I.t j - (I.s j + 1) = -(1 / 2) := by linarith only [hhalf]
      change |I.t j - (I.s j + 1)| = 1 / 2
      rw [hz, abs_neg, abs_of_nonneg (by norm_num)]
  have he := walk_dist G j v
  rw [hv, ha] at he
  have huv : v = u := by
    apply Subtype.ext
    apply mul_left_cancel₀ (half_pos (l.property (I.q j).val.1)).ne'
    calc
      _ = dist p.val (G.hexagon.vertex (cuffIndex j)) := by rw [he]; ring
      _ = _ := hd
  subst v
  have h := edge_cutMap w G I.hst I.hts I.he (cuffIndex j) u p hv.symm
  simp only [walkEdge, alternate_cuff, cuffWalkArc] at h
  rw [h]
  apply (boundaryAt_eq_iff _ _ _).mpr
  cases side j
  · have harg : cuffWalkParameter (I.s j) (I.t j) false u =
        I.s j + angularSign false * (u.val / 2) := by
      simp [cuffWalkParameter, angularSign, hhalf] <;> ring
    rw [harg]
  · have harg : cuffWalkParameter (I.s j) (I.t j) true u =
        I.s j + angularSign true * (u.val / 2) + 1 := by
      simp [cuffWalkParameter, angularSign, hhalf] <;> ring
    rw [harg, AddCircle.coe_add_period]

private theorem vertexIndex_cuff_next (a j : Fin 3) :
    vertexIndex a false (cuffIndex j + 1) = cuffIndex (cuffLabel a false j) + 1 := by
  fin_cases a <;> fin_cases j <;> decide +kernel

private theorem vertexIndex_cuff (a j : Fin 3) :
    vertexIndex a false (cuffIndex j) = cuffIndex (cuffLabel a false j) := by
  exact sideIndex_cuff a false j

theorem cuff_half_formula {k flip : Bool} {r : Fin 3} {P : CutPants I}
    (M : MarkedCut (k := k) I r P flip) (j : Fin 3) (c : Bool) (u : unitInterval) :
    M.equiv (pieceInclusion (hexagon l k) c (half (hexagon l k) j u)) =
      boundaryAt (I.T (I.q (cuffLabel r false j))) (I.s (cuffLabel r false j) +
        angularSign (if sheet flip c then P.side₁ (cuffLabel r false j) else P.side₀ (cuffLabel r false j)) *
          (u.val / 2)) := by
  let k' := cuffLabel r false j
  let H := P.G₀.hexagon
  let K := hexagon l k
  let J := P.G₁.hexagon
  obtain ⟨p, hp⟩ := M.pieceEquiv.surjective (half K j u)
  have hface : p.val ∈ H.side (cuffIndex k') := by
    have hh := (M.faces (cuffIndex j) p.val).mp
      (show M.motion p.val ∈ K.side (cuffIndex j) from
        (M.piece_val p) ▸ (hp.symm ▸ half_mem_side K j u))
    simpa only [sideIndex_cuff, k'] using hh
  have hdist : dist p.val (H.vertex (cuffIndex k')) = l.val (I.q k').val.1 / 2 * u.val := by
    have hm := M.vertices (cuffIndex j)
    rw [vertexIndex_cuff] at hm
    rw [← M.motion.dist_eq, hm, ← M.piece_val, hp, ← P.length₀ k']
    have hlen : H.length (cuffIndex k') = K.length (cuffIndex j) := by
      unfold RightAngledHexagon.length
      rw [← M.motion.dist_eq, hm]
      congr 1
      simpa only [vertexIndex_cuff_next, k'] using M.vertices (cuffIndex j + 1)
    rw [hlen]
    change dist (half K j u) (start K j) = _
    calc
      _ = dist (half K j u) (half K j 0) :=
        congrArg (dist (half K j u)) (half K j).source.symm
      _ = _ := by
        rw [half_dist]
        change _ * |u.val - 0| = _
        rw [sub_zero, abs_of_nonneg u.property.1]
  have hflip : sheet flip (sheet flip c) = c := by cases flip <;> simp [sheet]
  have h := M.pieces (sheet flip c) p
  rw [hflip, hp] at h
  rw [h]
  cases hc : sheet flip c
  · change P.equiv (left H p) = _
    rw [P.on_left]
    exact cutMap_cuff_half P.G₀ k' (arc_half_period P k') u p hface hdist
  · let T := pieceMotion J H P.motion P.vertices
    obtain ⟨q, rfl⟩ := T.surjective p
    have hq : q.val ∈ J.side (cuffIndex k') :=
      (mem_side_transport J H P.motion P.vertices (cuffIndex k') q.val).mp hface
    have hdq : dist q.val (J.vertex (cuffIndex k')) = l.val (I.q k').val.1 / 2 * u.val := by
      rw [← P.motion.dist_eq, P.vertices]
      exact hdist
    change P.equiv (right H (T q)) = _
    rw [P.on_right]
    exact cutMap_cuff_half P.G₁ k' (arc_half_period P k') u q hq hdq

end Bolza.ThetaFamily.Dumbbell.RealizeCuffArcs

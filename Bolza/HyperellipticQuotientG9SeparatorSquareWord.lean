/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorTorusPieces
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSquareWord

open Set Topology
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces

private def lower : Path ((0, 0) : Square) (1, 0) :=
  ⟨⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩

private def right : Path ((1, 0) : Square) (1, 1) :=
  ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩

private def upper : Path ((1, 1) : Square) (0, 1) :=
  ⟨⟨fun t => (unitInterval.symm t, 1), unitInterval.continuous_symm.prodMk continuous_const⟩,
    Prod.ext unitInterval.symm_zero rfl, Prod.ext unitInterval.symm_one rfl⟩

private def left : Path ((0, 1) : Square) (0, 0) :=
  ⟨⟨fun t => (0, unitInterval.symm t), continuous_const.prodMk unitInterval.continuous_symm⟩,
    Prod.ext rfl unitInterval.symm_zero, Prod.ext rfl unitInterval.symm_one⟩

/-- The positive walk around the four sides of the parameter square. -/
@[no_expose] def walk : Path ((0, 0) : Square) (0, 0) := ((lower.trans right).trans upper).trans left

private theorem on_edge (t : unitInterval) :
    (walk t).1 = 0 ∨ (walk t).1 = 1 ∨ (walk t).2 = 0 ∨ (walk t).2 = 1 := by
  have h : walk t ∈ range walk := mem_range_self t
  rw [walk, Path.trans_range, Path.trans_range, Path.trans_range] at h
  rcases h with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
  · exact Or.inr (Or.inr (Or.inl (congrArg Prod.snd hs).symm))
  · exact Or.inr (Or.inl (congrArg Prod.fst hs).symm)
  · exact Or.inr (Or.inr (Or.inr (congrArg Prod.snd hs).symm))
  · exact Or.inl (congrArg Prod.fst hs).symm

/-- The square walk covers all four parameter edges. -/
theorem walk_range : range walk = {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact on_edge t
  · rintro ⟨x,y⟩ (h | h | h | h)
    · have hx : x = 0 := h
      subst x
      rw [walk, Path.trans_range]
      exact Or.inr ⟨unitInterval.symm y, Prod.ext rfl (unitInterval.symm_symm y)⟩
    · have hx : x = 1 := h
      subst x
      rw [walk, Path.trans_range, Path.trans_range, Path.trans_range]
      exact Or.inl (Or.inl (Or.inr (mem_range_self y)))
    · have hy : y = 0 := h
      subst y
      rw [walk, Path.trans_range, Path.trans_range, Path.trans_range]
      exact Or.inl (Or.inl (Or.inl (mem_range_self x)))
    · have hy : y = 1 := h
      subst y
      rw [walk, Path.trans_range, Path.trans_range]
      exact Or.inl (Or.inr ⟨unitInterval.symm x, Prod.ext (unitInterval.symm_symm x) rfl⟩)

private def liftSide (s t : unitInterval) : ℝ :=
  1 - t.val / 2 + s.val * (1 / 4 - t.val / 2)

private def turn (s t : unitInterval) : UnitAddCircle := circlePoint (liftSide s t)

private theorem turn_continuous : Continuous (fun p : Square => turn p.1 p.2) := by
  unfold turn liftSide
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
  exact (continuous_const.sub ((continuous_subtypeVal.comp continuous_snd).div_const 2)).add
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_const.sub ((continuous_subtypeVal.comp continuous_snd).div_const 2)))

private theorem turn_zero_mem (s : unitInterval) : turn s 0 ∈ range near := by
  rw [near_range]
  refine ⟨s.val / 4, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩, ?_⟩
  change circlePoint (s.val / 4) = circlePoint (liftSide s 0)
  have h : liftSide s 0 = s.val / 4 + 1 := by
    change 1 - 0 / 2 + s.val * (1 / 4 - 0 / 2) = _
    ring
  rw [h, circlePoint_period]

private theorem turn_one_mem (s : unitInterval) : turn s 1 ∈ range near := by
  rw [near_range]
  refine ⟨liftSide s 1, ?_, rfl⟩
  change (1 : ℝ) - 1 / 2 + s.val * (1 / 4 - 1 / 2) ∈ Icc 0 (1 / 2)
  exact ⟨by linarith [s.property.2], by linarith [s.property.1]⟩

private theorem turn_endpoints : turn 1 1 = turn 1 0 := by
  have h : liftSide 1 0 = liftSide 1 1 + 1 := by
    change (1 : ℝ) - 0 / 2 + 1 * (1 / 4 - 0 / 2) =
      (1 - 1 / 2 + 1 * (1 / 4 - 1 / 2)) + 1
    norm_num
  change circlePoint (liftSide 1 1) = circlePoint (liftSide 1 0)
  rw [h, circlePoint_period]

private def squareMap (s : unitInterval) (p : Square) : UnitAddCircle × UnitAddCircle :=
  (turn s p.1, turn s p.2)

private theorem walk_mem (s t : unitInterval) : squareMap s (walk t) ∈ squareTorus := by
  change turn s (walk t).1 ∈ range near ∨ turn s (walk t).2 ∈ range near
  rcases on_edge t with h | h | h | h
  · exact Or.inl (by rw [h]; exact turn_zero_mem s)
  · exact Or.inl (by rw [h]; exact turn_one_mem s)
  · exact Or.inr (by rw [h]; exact turn_zero_mem s)
  · exact Or.inr (by rw [h]; exact turn_one_mem s)

/-- The moving basepoint of the expanded square. -/
@[no_expose] def squareBase (s : unitInterval) : squareTorus :=
  ⟨(turn s 0, turn s 0), Or.inl (turn_zero_mem s)⟩

private theorem family_continuous : Continuous (fun p : Square => squareMap p.1 (walk p.2)) :=
  (turn_continuous.comp (continuous_fst.prodMk (continuous_fst.comp (walk.continuous.comp continuous_snd)))).prodMk
    (turn_continuous.comp (continuous_fst.prodMk (continuous_snd.comp (walk.continuous.comp continuous_snd))))

/-- A boundary period through the square at the given expansion parameter. -/
@[no_expose] def rectangleLoop (s : unitInterval) : Path (squareBase s) (squareBase s) :=
  ⟨⟨fun t => ⟨squareMap s (walk t), walk_mem s t⟩,
    (family_continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    Subtype.ext (congrArg (squareMap s) walk.source),
    Subtype.ext (congrArg (squareMap s) walk.target)⟩

@[no_expose] def horizontal : Path (squareBase 1) (squareBase 1) :=
  ⟨⟨fun t => ⟨(turn 1 t, turn 1 0), Or.inr (turn_zero_mem 1)⟩,
    ((turn_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const).subtype_mk _⟩,
    rfl, Subtype.ext (Prod.ext turn_endpoints rfl)⟩

@[no_expose] def vertical : Path (squareBase 1) (squareBase 1) :=
  ⟨⟨fun t => ⟨(turn 1 0, turn 1 t), Or.inl (turn_zero_mem 1)⟩,
    (continuous_const.prodMk (turn_continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
    rfl, Subtype.ext (Prod.ext rfl turn_endpoints)⟩

/-- At full expansion each coordinate loop makes one negative turn
with the other coordinate fixed at the center of the near arc. -/
theorem generator_coordinates (t : unitInterval) :
    (horizontal t).val = (circlePoint (5 / 4 - t.val), circlePoint (1 / 4)) ∧
      (vertical t).val = (circlePoint (1 / 4), circlePoint (5 / 4 - t.val)) := by
  have hv (u : unitInterval) : turn 1 u = circlePoint (5 / 4 - u.val) := by
    apply congrArg circlePoint
    change 1 - u.val / 2 + 1 * (1 / 4 - u.val / 2) = 5 / 4 - u.val
    ring
  have h₀ : turn 1 0 = circlePoint (1 / 4) := by
    rw [hv]
    change circlePoint (5 / 4 - 0) = circlePoint (1 / 4)
    rw [show (5 / 4 : ℝ) - 0 = 1 / 4 + 1 by norm_num, circlePoint_period]
  exact ⟨Prod.ext (hv t) h₀, Prod.ext h₀ (hv t)⟩

private theorem trans_match {A B W : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a b c : A} {d e k : B}
    (p : Path a b) (q : Path b c) (r : Path d e) (s : Path e k)
    (f : A → W) (g : B → W)
    (hp : ∀ t, f (p t) = g (r t)) (hq : ∀ t, f (q t) = g (s t))
    (t : unitInterval) : f (p.trans q t) = g (r.trans s t) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, dif_pos h]
    exact hp _
  · simp only [Path.trans_apply, dif_neg h]
    exact hq _

private theorem rectangleLoop_one :
    rectangleLoop 1 =
      (((horizontal.trans vertical).trans horizontal.symm).trans vertical.symm) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change squareMap 1 (walk t) =
    ((((horizontal.trans vertical).trans horizontal.symm).trans vertical.symm) t).val
  have h₀ (u : unitInterval) : squareMap 1 (lower u) = (horizontal u).val := rfl
  have h₁ (u : unitInterval) : squareMap 1 (right u) = (vertical u).val :=
    Prod.ext turn_endpoints rfl
  have h₂ (u : unitInterval) : squareMap 1 (upper u) = (horizontal.symm u).val :=
    Prod.ext rfl turn_endpoints
  have h₃ (u : unitInterval) : squareMap 1 (left u) = (vertical.symm u).val := rfl
  have h₀₁ := trans_match lower right horizontal vertical (squareMap 1) Subtype.val h₀ h₁
  have h₀₁₂ := trans_match (lower.trans right) upper (horizontal.trans vertical) horizontal.symm
    (squareMap 1) Subtype.val h₀₁ h₂
  exact trans_match ((lower.trans right).trans upper) left
    ((horizontal.trans vertical).trans horizontal.symm) vertical.symm
    (squareMap 1) Subtype.val h₀₁₂ h₃ t

/-- The square rim expands to the two coordinate generator loops in
commutator order, through loops lying in the square-torus region. -/
theorem rectangle_commutator :
    ContinuousMap.HomotopicWith (rectangleLoop 0).toContinuousMap
      ((((horizontal.trans vertical).trans horizontal.symm).trans vertical.symm).toContinuousMap)
      (fun f => f 1 = f 0) := by
  rw [← rectangleLoop_one]
  refine ⟨{ toFun := fun p => rectangleLoop p.1 p.2
            continuous_toFun := family_continuous.subtype_mk _
            map_zero_left := fun _ => rfl
            map_one_left := fun _ => rfl
            prop' := fun s => (rectangleLoop s).target.trans (rectangleLoop s).source.symm }⟩

/-- At expansion parameter zero the loop is the four-side walk around
the removed square. -/
theorem rectangleLoop_zero (t : unitInterval) :
    (rectangleLoop 0 t).val = (far (walk t).1, far (walk t).2) := by
  change (turn 0 (walk t).1, turn 0 (walk t).2) = _
  have hf (u : unitInterval) : turn 0 u = far u := by
    apply congrArg circlePoint
    change 1 - u.val / 2 + 0 * (1 / 4 - u.val / 2) = 1 - u.val / 2
    ring
  exact Prod.ext (hf _) (hf _)

end Bolza.HyperellipticQuotientG9SeparatorSquareWord

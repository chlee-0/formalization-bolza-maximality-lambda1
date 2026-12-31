/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.ReplayTrialCheck
import Bolza.KYFiniteReplay.TrialIntegerMatrix
import Bolza.KYFiniteReplay.TrialIntegerPhaseVertices
import Bolza.KYFiniteReplay.TrialIntegerScore

/-! Check a trial action on the stored dyadic length and twist grids. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplayIntegerTrialCheck

open Analytic (Basis Block Coefficients Tables)
open Basic (Bits Cell LengthCell Problem Trial trialNormSq)
open LengthReplayBounds (corner normalized)
open Replay (Action InBlock)
open ReplayTrialCheck (orderCheck)
open TrialIntegerInterval (Interval)
open TrialIntegerPolarization (blockCenter coordinate gridCell)
open TrialPhaseMatrix (cosineSlot)
open TrialPolarMatrix (centered centered_swap)
open TrialReplay (VertexBounds centeringFactor)
open scoped BigOperators

private def depth (L : LengthCell) : ℕ :=
  Nat.log2 (((13 / 100 : ℚ) / L.width).num.natAbs)

private def key (B : Block) (i : Fin 3) : ℤ :=
  ⌊(B.center i - 273 / 100) / (13 / 100)⌋

private def phaseKey (t : ℚ) : ℤ := ⌊4096 * t⌋

private def phases (Q : Cell) (i : Fin 3) : Option (Fin 3 → Interval × Interval) :=
  TrialIntegerPhaseVertices.lookup (phaseKey (Q.twists i).lo) (phaseKey (Q.twists i).hi)

private def boxes (Q : Cell) (i : Fin 3) : Fin 3 → Interval × Interval :=
  (phases Q i).getD (fun _ => ((0, 0), (0, 0)))

private def phaseReady (Q : Cell) (i : Fin 3) : Prop :=
  let L := (Q.twists i).lo
  let R := (Q.twists i).hi
  let k := phaseKey L
  let l := phaseKey R
  L = (k : ℚ) / 4096 ∧ R = (l : ℚ) / 4096 ∧ k ≤ l ∧ l - k ≤ 2048 ∧
    (phases Q i).isSome = true

private instance (Q : Cell) (i : Fin 3) : Decidable (phaseReady Q i) := by
  unfold phaseReady
  infer_instance

private theorem boxes_sound {Q : Cell} (h : ∀ i, phaseReady Q i) (i j : Fin 3) :
    let v := PhaseTriangle.vertex (Real.pi * (Q.twists i).lo) (Real.pi * (Q.twists i).hi) j
    (boxes Q i j).1.Contains ((2 : ℝ) ^ (31 : ℕ) * v.1) ∧
      (boxes Q i j).2.Contains ((2 : ℝ) ^ (31 : ℕ) * v.2) := by
  obtain ⟨hl, hr, ho, hw, hp⟩ := h i
  have hlR : ((Q.twists i).lo : ℝ) = (phaseKey (Q.twists i).lo : ℝ) / 4096 := by
    exact_mod_cast hl
  have hrR : ((Q.twists i).hi : ℝ) = (phaseKey (Q.twists i).hi : ℝ) / 4096 := by
    exact_mod_cast hr
  have hLookup : phases Q i = some (boxes Q i) := by
    cases he : phases Q i with
    | none =>
      change (phases Q i).isSome = true at hp
      rw [he] at hp
      cases hp
    | some p =>
      apply congrArg some
      unfold boxes
      rw [he] <;> rfl
  have hv := TrialIntegerPhaseVertices.lookup_contains hLookup ho hw j
  simpa only [mul_div_assoc, ← hlR, ← hrR] using hv

private def bound (z : Trial) (u : ℚ) : ℤ :=
  ⌊(2 : ℚ) ^ (87 : ℕ) * (u * ∑ i : Fin 5, (z i : ℚ) ^ 2)⌋

private theorem bound_sound (z : Trial) (u : ℚ) :
    (bound z u : ℝ) / 2 ^ (87 : ℕ) ≤ (u : ℝ) * trialNormSq z := by
  have h : (bound z u : ℚ) ≤ (2 : ℚ) ^ (87 : ℕ) * (u * ∑ i : Fin 5, (z i : ℚ) ^ 2) :=
    Int.floor_le _
  have hr : ((bound z u : ℚ) : ℝ) ≤
      (((2 : ℚ) ^ (87 : ℕ) * (u * ∑ i : Fin 5, (z i : ℚ) ^ 2) : ℚ) : ℝ) :=
    Rat.cast_le.mpr h
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum,
    trialNormSq] at hr ⊢
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hr)

private def matrix (B : Block) (pi : Basic.Interval) (L : LengthCell) (b c : Bits) :
    Basis → Basis → Interval :=
  TrialIntegerMatrix.matrix B pi (depth L) (coordinate (depth L) L.index (key B) b)
    (coordinate (depth L) L.index (key B) c)

private def lower (I : Interval) : ℤ := I.1 - (I.2 : ℤ)

private theorem nonneg_of_lower {I : Interval} {r : ℝ}
    (h : I.Contains ((2 : ℝ) ^ (25 : ℕ) * r)) (hLo : 0 ≤ lower I) : 0 ≤ r := by
  have hReal : 0 ≤ (I.1 : ℝ) - (I.2 : ℝ) := by
    unfold lower at hLo
    exact_mod_cast hLo
  have hBound : (I.1 : ℝ) - (I.2 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * r := by
    have hlo := (abs_le.mp h).1
    linarith only [hlo]
  exact nonneg_of_mul_nonneg_right (hReal.trans hBound) (by positivity : (0 : ℝ) < 2 ^ (25 : ℕ))

private def orderedPair (L : LengthCell) (b c : Bits) : Prop :=
  let v := corner L b
  let w := corner L c
  (v 0 ≤ v 1 ∧ v 1 ≤ v 2) ∧ (w 0 ≤ w 1 ∧ w 1 ≤ w 2) ∧
    TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c

private instance (L : LengthCell) (b c : Bits) : Decidable (orderedPair L b c) := by
  unfold orderedPair
  infer_instance

private def checkPairs (Q : Cell) (B : Block) (pi : Basic.Interval) (z : Trial) (u : ℚ) : Bool :=
  Basic.allBits.all fun b => Basic.allBits.all fun c =>
    if orderedPair Q.lengths b c then
      let M := matrix B pi Q.lengths b c
      decide (∀ i : Fin 3, 0 ≤ lower (M (.inl (cosineSlot i)) (.inl (cosineSlot i))) ∧
        0 ≤ lower (M (.inr i) (.inr i))) &&
        TrialIntegerScore.check M z (boxes Q) (bound z u)
    else true

private noncomputable def lengthPoint (B : Block) (L : LengthCell) (b : Bits) (i : Fin 3) : ℝ :=
  normalized B (corner L b) i

private theorem grid_agrees (L : LengthCell) (ho : L.origin = 273 / 100)
    (hw : L.width = (13 / 100) / 2 ^ depth L) :
    L = gridCell (depth L) L.index := by
  cases L
  simp only [gridCell, LengthCell.mk.injEq, and_true] at *
  exact ⟨ho, hw⟩

private theorem vertex_bounds {Q : Cell} {B : Block} {pi : Basic.Interval}
    {a : Coefficients} {z : Trial} {u : ℚ}
    (hGrid : Q.lengths = gridCell (depth Q.lengths) Q.lengths.index)
    (hCenter : B.center = blockCenter (key B)) (ha : a.enclosed B)
    (hPi : pi.contains Real.pi) (hArea : B.U.hi < pi.lo) (hPhase : ∀ i, phaseReady Q i)
    (h : checkPairs Q B pi z u = true) (b c : Bits)
    (hb : Monotone (corner Q.lengths b)) (hc : Monotone (corner Q.lengths c))
    (hbc : TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c) :
    VertexBounds Q z
      (centered a (lengthPoint B Q.lengths b) (lengthPoint B Q.lengths c) (centeringFactor (B.U.hi : ℝ)))
      ((u : ℝ) * trialNormSq z) := by
  have hRow := List.all_eq_true.mp h b (Basic.mem_allBits b)
  have hPair := List.all_eq_true.mp hRow c (Basic.mem_allBits c)
  have hOrdered : orderedPair Q.lengths b c :=
    ⟨⟨hb (by decide : (0 : Fin 3) ≤ 1), hb (by decide : (1 : Fin 3) ≤ 2)⟩,
      ⟨hc (by decide : (0 : Fin 3) ≤ 1), hc (by decide : (1 : Fin 3) ≤ 2)⟩, hbc⟩
  simp only [ite_eq_left hOrdered, Bool.and_eq_true, decide_eq_true_eq] at hPair
  have hM (i j : Basis) :
      (matrix B pi Q.lengths b c i j).Contains ((2 : ℝ) ^ (25 : ℕ) *
        centered a (lengthPoint B Q.lengths b) (lengthPoint B Q.lengths c)
          (centeringFactor (B.U.hi : ℝ)) i j) := by
    change (matrix B pi Q.lengths b c i j).Contains ((2 : ℝ) ^ (25 : ℕ) *
      centered a (fun k => (normalized B (corner Q.lengths b) k : ℝ))
        (fun k => (normalized B (corner Q.lengths c) k : ℝ)) (centeringFactor (B.U.hi : ℝ)) i j)
    simpa only [← hGrid, matrix] using
      TrialIntegerMatrix.corner_contains hCenter ha hPi hArea (depth Q.lengths) Q.lengths.index b c i j
  refine ⟨fun i => nonneg_of_lower (hM _ _) (hPair.1 i).1,
    fun i => nonneg_of_lower (hM _ _) (hPair.1 i).2, ?_⟩
  intro pick
  exact (TrialIntegerScore.score_le_of_check hM (TrialPolarMatrix.centered_symmetric a _ _ _)
    (TrialPolarMatrix.even_odd a _ _ _) (TrialPolarMatrix.odd_even a _ _ _)
    (boxes_sound hPhase) hPair.2 pick).trans (bound_sound z u)

private def Ready (data : Tables) (Q : Cell) (B : Block) (z : Trial) (u : ℚ) : Prop :=
  u < -1 / 10000 ∧ InBlock Q B ∧ 0 < Q.lengths.width ∧ orderCheck Q ∧
    B.U.hi < data.scalars.pi.lo ∧ (∀ i, (Q.twists i).hi - (Q.twists i).lo ≤ 1 / 2) ∧
    (∃ i : Fin 5, z i ≠ 0) ∧ Q.lengths.origin = 273 / 100 ∧
    Q.lengths.width = (13 / 100) / 2 ^ depth Q.lengths ∧
    (∀ i, B.center i = blockCenter (key B) i) ∧ ∀ i, phaseReady Q i

private instance (data : Tables) (Q : Cell) (B : Block) (z : Trial) (u : ℚ) :
    Decidable (Ready data Q B z u) := by
  unfold Ready
  infer_instance

/-- Check a trial leaf using the integer polarization, directed phase boxes and
grouped score. The width, block center and twist grid are checked explicitly. -/
def check (data : Tables) (Q : Cell) (slot column : Nat) (u : ℚ) : Bool :=
  match data.blocks[slot]?, data.columns[column]? with
  | some B, some z => decide (Ready data Q B z u) && checkPairs Q B data.scalars.pi z u
  | _, _ => false

theorem sound {problem : Problem} {data : Tables} {Q : Cell} {slot column : Nat} {u : ℚ}
    (h : check data Q slot column u = true) : (Action.trial slot column u).checked problem data Q := by
  cases hB : data.blocks[slot]? with
  | none => simp [check, hB] at h
  | some B =>
    cases hZ : data.columns[column]? with
    | none => simp [check, hB, hZ] at h
    | some z =>
      simp only [check, hB, hZ, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hU, hBlock, hWidth, hOrder, hArea, hTwist, ⟨i, hi⟩, ho, hw, hCenter, hPhase⟩,
        hPairs⟩ := h
      have hz : z ≠ 0 := fun he => hi (congrFun he i)
      apply TrialReplay.checked_trial hU hB hZ hz hBlock hWidth hOrder hArea hTwist
      intro hScalars a ha b c hb hc
      have pair := vertex_bounds (grid_agrees Q.lengths ho hw) (funext hCenter) ha hScalars.1
        hArea hPhase hPairs
      rcases le_total (TrialLowerReplay.cornerIndex b) (TrialLowerReplay.cornerIndex c) with h | h
      · exact pair b c hb hc h
      · have hs : centered a (lengthPoint B Q.lengths b) (lengthPoint B Q.lengths c)
            (centeringFactor (B.U.hi : ℝ)) =
          centered a (lengthPoint B Q.lengths c) (lengthPoint B Q.lengths b)
            (centeringFactor (B.U.hi : ℝ)) := by
          funext i j
          exact centered_swap a _ _ _ i j
        change VertexBounds Q z
          (centered a (lengthPoint B Q.lengths b) (lengthPoint B Q.lengths c)
            (centeringFactor (B.U.hi : ℝ))) ((u : ℝ) * trialNormSq z)
        rw [hs]
        exact pair c b hc hb h

end Bolza.KYFiniteReplay.ReplayIntegerTrialCheck

#print axioms Bolza.KYFiniteReplay.ReplayIntegerTrialCheck.sound

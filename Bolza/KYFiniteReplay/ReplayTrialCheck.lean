/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialLowerReplay
import Bolza.KYFiniteReplay.PhaseTriangleIntervals
import Bolza.S33PsiFastEvaluatorMaterialize

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ReplayTrialCheck

open Basic (Bits Cell LengthCell Problem Trial)
open Analytic (Basis Block Tables)
open LengthReplayBounds (corner normalized)
open Replay (Action InBlock)
open S33PsiIntervalArithmetic (Interval)
open scoped BigOperators

private def phaseKey (q : ℚ) : ℤ := ⌊4096 * q⌋

private def phaseReady (Q : Cell) (i : Fin 3) : Prop :=
  let L := (Q.twists i).lo
  let R := (Q.twists i).hi
  let k := phaseKey L
  let l := phaseKey R
  L = (k : ℚ) / 4096 ∧ R = (l : ℚ) / 4096 ∧ k ≤ l ∧ l - k ≤ 2048 ∧
    (PhaseGrid.phase k).isSome = true ∧ (PhaseGrid.phase l).isSome = true

private instance (Q : Cell) (i : Fin 3) : Decidable (phaseReady Q i) := by
  unfold phaseReady
  infer_instance

private def phaseDefault : Basic.Interval × Basic.Interval := (⟨0, 0⟩, ⟨0, 0⟩)

private def phaseAt (q : ℚ) : Basic.Interval × Basic.Interval :=
  (PhaseGrid.phase (phaseKey q)).getD phaseDefault

private theorem phaseAt_lookup {q : ℚ} (h : (PhaseGrid.phase (phaseKey q)).isSome = true) :
    PhaseGrid.phase (phaseKey q) = some (phaseAt q) := by
  cases he : PhaseGrid.phase (phaseKey q) <;> simp_all [phaseAt]

private def boxes (Q : Cell) (i j : Fin 3) : Interval × Interval :=
  let L := phaseAt (Q.twists i).lo
  let R := phaseAt (Q.twists i).hi
  let p := PhaseTriangleIntervals.triangle L.1 L.2 R.1 R.2 j
  (S33PsiPrecisionRounding.roundOut 24 ⟨p.1.lo, p.1.hi⟩,
    S33PsiPrecisionRounding.roundOut 24 ⟨p.2.lo, p.2.hi⟩)

private theorem boxes_sound {Q : Cell} (h : ∀ i, phaseReady Q i) (i j : Fin 3) :
    let q := PhaseTriangle.vertex (Real.pi * (Q.twists i).lo) (Real.pi * (Q.twists i).hi) j
    (boxes Q i j).1.Contains q.1 ∧ (boxes Q i j).2.Contains q.2 := by
  obtain ⟨hl, hr, ho, hw, hL, hR⟩ := h i
  have hlR : ((Q.twists i).lo : ℝ) = (phaseKey (Q.twists i).lo : ℝ) / 4096 := by
    exact_mod_cast hl
  have hrR : ((Q.twists i).hi : ℝ) = (phaseKey (Q.twists i).hi : ℝ) / 4096 := by
    exact_mod_cast hr
  have hoR : (phaseKey (Q.twists i).lo : ℝ) ≤ (phaseKey (Q.twists i).hi : ℝ) := by
    exact_mod_cast ho
  have hwR : (phaseKey (Q.twists i).hi : ℝ) - (phaseKey (Q.twists i).lo : ℝ) ≤ 2048 := by
    exact_mod_cast hw
  obtain ⟨hC, hS⟩ := PhaseGrid.phase_sound (phaseAt_lookup hL)
  obtain ⟨hD, hT⟩ := PhaseGrid.phase_sound (phaseAt_lookup hR)
  rw [mul_div_assoc, ← hlR] at hC hS
  rw [mul_div_assoc, ← hrR] at hD hT
  have hOrder := mul_le_mul_of_nonneg_left hoR Real.pi_pos.le
  have hWidth := mul_le_mul_of_nonneg_left hwR Real.pi_pos.le
  have h1 : Real.pi * (Q.twists i).lo ≤ Real.pi * (Q.twists i).hi := by
    rw [hlR, hrR, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hOrder (by norm_num)
  have h2 : Real.pi * (Q.twists i).hi - Real.pi * (Q.twists i).lo ≤ Real.pi / 2 := by
    rw [hlR, hrR, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← mul_sub]
    apply (div_le_iff₀ (by norm_num)).2
    linarith only [hWidth]
  have hv := PhaseTriangleIntervals.contains_vertex h1 h2 hC hS hD hT j
  exact ⟨S33PsiPrecisionRounding.contains_roundOut 24 hv.1,
    S33PsiPrecisionRounding.contains_roundOut 24 hv.2⟩

private def ordered (v : Fin 3 → ℚ) : Prop := v 0 ≤ v 1 ∧ v 1 ≤ v 2

private instance (v : Fin 3 → ℚ) : Decidable (ordered v) :=
  inferInstanceAs (Decidable (v 0 ≤ v 1 ∧ v 1 ≤ v 2))

private theorem ordered_of_mono {v : Fin 3 → ℚ} (h : Monotone v) : ordered v :=
  ⟨h (by decide : (0 : Fin 3) ≤ 1), h (by decide : (1 : Fin 3) ≤ 2)⟩

private def beta (data : Tables) (B : Block) :=
  TrialEntryIntervals.centering data.scalars.pi B.U.hi

private def bound (z : Trial) (u : ℚ) : ℚ := u * ∑ i : Fin 5, (z i : ℚ) ^ 2

private def checkPairs (data : Tables) (Q : Cell) (B : Block) (z : Trial) (u : ℚ) : Bool :=
  Basic.allBits.all fun b => Basic.allBits.all fun c =>
    if ordered (corner Q.lengths b) ∧ ordered (corner Q.lengths c) ∧
        TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c then
      TrialLowerReplay.checkPair B (beta data B) (normalized B (corner Q.lengths b))
        (normalized B (corner Q.lengths c)) z (boxes Q) (bound z u)
    else true

private theorem checkPairs_sound {data : Tables} {Q : Cell} {B : Block} {z : Trial} {u : ℚ}
    (h : checkPairs data Q B z u = true)
    (b c : Bits) (hb : Monotone (corner Q.lengths b)) (hc : Monotone (corner Q.lengths c))
    (hbc : TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c) :
    TrialLowerReplay.PairChecks B (beta data B) (normalized B (corner Q.lengths b))
      (normalized B (corner Q.lengths c)) z (boxes Q) (bound z u) := by
  have hRow := List.all_eq_true.mp h b (Basic.mem_allBits b)
  have hPair := List.all_eq_true.mp hRow c (Basic.mem_allBits c)
  have hOrdered : ordered (corner Q.lengths b) ∧ ordered (corner Q.lengths c) ∧
      TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c :=
    ⟨ordered_of_mono hb, ordered_of_mono hc, hbc⟩
  exact TrialLowerReplay.pairChecks_of_check
    (by simpa only [ite_eq_left hOrdered] using hPair)

instance (Q : Cell) (B : Block) : Decidable (InBlock Q B) := by
  unfold InBlock
  infer_instance

def orderCheck (Q : Cell) : Prop :=
  ∀ i j : Fin 3, i ≤ j → Q.lengths.index i ≤ Q.lengths.index j

instance (Q : Cell) : Decidable (orderCheck Q) := by
  unfold orderCheck
  infer_instance

private def Ready (data : Tables) (Q : Cell) (B : Block) (z : Trial) (u : ℚ) : Prop :=
  u < -1 / 10000 ∧ InBlock Q B ∧ 0 < Q.lengths.width ∧ orderCheck Q ∧
    B.U.hi < data.scalars.pi.lo ∧ (∀ i, (Q.twists i).hi - (Q.twists i).lo ≤ 1 / 2) ∧
    (∃ i : Fin 5, z i ≠ 0) ∧ ∀ i, phaseReady Q i

private instance (data : Tables) (Q : Cell) (B : Block) (z : Trial) (u : ℚ) :
    Decidable (Ready data Q B z u) := by
  unfold Ready
  infer_instance

private theorem sound_of_pairs {problem : Problem} {data : Tables} {Q : Cell}
    {slot column : Nat} {u : ℚ} {B : Block} {z : Trial}
    (hB : data.blocks[slot]? = some B) (hZ : data.columns[column]? = some z)
    (hReady : Ready data Q B z u)
    (hPairs : ∀ b c : Bits, Monotone (corner Q.lengths b) → Monotone (corner Q.lengths c) →
      TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c →
      TrialLowerReplay.PairChecks B (beta data B) (normalized B (corner Q.lengths b))
        (normalized B (corner Q.lengths c)) z (boxes Q) (bound z u)) :
    (Action.trial slot column u).checked problem data Q := by
  obtain ⟨hU, hBlock, hWidth, hOrder, hArea, hTwist, ⟨i, hi⟩, hPhase⟩ := hReady
  apply TrialLowerReplay.checked_trial hU hB hZ _ hBlock hWidth hOrder hArea hTwist (boxes Q)
    (boxes_sound hPhase) hPairs
  intro he
  exact hi (congrFun he i)

def check (data : Tables) (Q : Cell) (slot column : Nat) (u : ℚ) : Bool :=
  match data.blocks[slot]?, data.columns[column]? with
  | some B, some z => decide (Ready data Q B z u) && checkPairs data Q B z u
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
      exact sound_of_pairs hB hZ h.1 (checkPairs_sound h.2)

/-- A trial leaf in a batch that supplies the same length cell and block slot
for every leaf. -/
structure Leaf where
  column : Nat
  upper : ℚ
  twists : Fin 3 → Basic.Interval

def Leaf.cell (leaf : Leaf) (L : LengthCell) : Cell := ⟨L, leaf.twists⟩

open S33PsiFastEvaluatorMaterialize (forFin forFin_eq withInterval withInterval_eq)

private def withBoxes (Q : Cell) (k : (Fin 3 → Fin 3 → Interval × Interval) → Bool) : Bool :=
  forFin 3 (fun i next =>
    forFin 3 (fun j done =>
      let box := boxes Q i j
      withInterval box.1 fun a => withInterval box.2 fun b => done (a, b))
      next) k

private theorem withBoxes_eq (Q : Cell) (k : (Fin 3 → Fin 3 → Interval × Interval) → Bool) :
    withBoxes Q k = k (boxes Q) := by
  unfold withBoxes
  apply forFin_eq
  intro i next
  apply forFin_eq
  intro j done
  simp only [withInterval_eq, Prod.mk.eta]

private def withSquare {n : Nat} (M : Fin n → Fin n → Interval)
    (k : (Fin n → Fin n → Interval) → Bool) : Bool :=
  forFin n (fun i next => forFin n (fun j => withInterval (M i j)) next) k

private theorem withSquare_eq {n : Nat} (M : Fin n → Fin n → Interval)
    (k : (Fin n → Fin n → Interval) → Bool) : withSquare M k = k M := by
  unfold withSquare
  apply forFin_eq
  intro i next
  exact forFin_eq n _ _ (fun j => withInterval_eq (M i j)) next

/-- Materialize the parity squares once for all leaves at the current pair.
The continuation can read their exact rounded endpoints at every phase choice. -/
private def withMatrix (M : Basis → Basis → Interval)
    (k : (Basis → Basis → Interval) → Bool) : Bool :=
  withSquare (fun i j : Fin 5 => M (.inl i) (.inl j)) fun even =>
  withSquare (fun i j : Fin 3 => M (.inr i) (.inr j)) fun odd =>
  k (fun i j => match i, j with
    | .inl i, .inl j => even i j
    | .inr i, .inr j => odd i j
    | a, b => M a b)

private theorem withMatrix_eq (M : Basis → Basis → Interval)
    (k : (Basis → Basis → Interval) → Bool) : withMatrix M k = k M := by
  unfold withMatrix
  rw [withSquare_eq, withSquare_eq]
  congr 1
  funext i j
  cases i <;> cases j <;> rfl

private structure Prepared where
  trial : Trial
  phaseBoxes : Fin 3 → Fin 3 → Interval × Interval
  scoreBound : ℚ

private def withLeaves (data : Tables) (L : LengthCell) (B : Block) :
    List Leaf → (List Prepared → Bool) → Bool
  | [], k => k []
  | leaf :: leaves, k =>
    match data.columns[leaf.column]? with
    | none => false
    | some z =>
      if Ready data (leaf.cell L) B z leaf.upper then
        withBoxes (leaf.cell L) fun phaseBoxes =>
          withLeaves data L B leaves fun tail => k (⟨z, phaseBoxes, bound z leaf.upper⟩ :: tail)
      else false

private theorem withLeaves_sound {data : Tables} {L : LengthCell} {B : Block}
    {leaves : List Leaf} {k : List Prepared → Bool} (h : withLeaves data L B leaves k = true) :
    ∃ ps, k ps = true ∧ ∀ leaf ∈ leaves, ∃ z,
      data.columns[leaf.column]? = some z ∧ Ready data (leaf.cell L) B z leaf.upper ∧
        (⟨z, boxes (leaf.cell L), bound z leaf.upper⟩ : Prepared) ∈ ps := by
  induction leaves generalizing k with
  | nil => exact ⟨[], h, by simp⟩
  | cons leaf leaves ih =>
    cases hZ : data.columns[leaf.column]? with
    | none => simp [withLeaves, hZ] at h
    | some z =>
      by_cases hReady : Ready data (leaf.cell L) B z leaf.upper
      · simp only [withLeaves, hZ, ite_eq_left hReady, withBoxes_eq] at h
        obtain ⟨ps, hk, hp⟩ := ih h
        refine ⟨_ :: ps, hk, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨z, hZ, hReady, List.mem_cons_self⟩
        · obtain ⟨w, hw, hr, hm⟩ := hp l hl
          exact ⟨w, hw, hr, List.mem_cons_of_mem _ hm⟩
      · simp [withLeaves, hZ, hReady] at h

private def checkPrepared (data : Tables) (L : LengthCell) (B : Block)
    (b : Bits) (ps : List Prepared) : Bool :=
  Basic.allBits.all fun c =>
    if ordered (corner L b) ∧ ordered (corner L c) ∧
        TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c then
      withMatrix (TrialLowerReplay.matrix B (beta data B) (normalized B (corner L b))
        (normalized B (corner L c))) fun M =>
          ps.all fun p => TrialLowerReplay.checkMatrix M p.trial p.phaseBoxes p.scoreBound
    else true

private theorem checkPrepared_sound {data : Tables} {L : LengthCell} {B : Block}
    {ps : List Prepared} {p : Prepared} {b : Bits}
    (h : checkPrepared data L B b ps = true) (hp : p ∈ ps) (c : Bits)
    (hb : Monotone (corner L b)) (hc : Monotone (corner L c))
    (hbc : TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c) :
    TrialLowerReplay.PairChecks B (beta data B) (normalized B (corner L b))
      (normalized B (corner L c)) p.trial p.phaseBoxes p.scoreBound := by
  have hPair := List.all_eq_true.mp h c (Basic.mem_allBits c)
  have hOrdered : ordered (corner L b) ∧ ordered (corner L c) ∧
      TrialLowerReplay.cornerIndex b ≤ TrialLowerReplay.cornerIndex c :=
    ⟨ordered_of_mono hb, ordered_of_mono hc, hbc⟩
  simp only [ite_eq_left hOrdered, withMatrix_eq] at hPair
  exact TrialLowerReplay.pairChecks_of_check (List.all_eq_true.mp hPair p hp)

/-- Fix the first corner so that the pair tests can be checked in separate
kernel reductions. Every matrix in the row is shared across all leaves. -/
def checkSharedRow (data : Tables) (L : LengthCell) (slot : Nat)
    (b : Bits) (leaves : List Leaf) : Bool :=
  match data.blocks[slot]? with
  | none => false
  | some B => withLeaves data L B leaves (checkPrepared data L B b)

theorem sound_shared {problem : Problem} {data : Tables} {L : LengthCell} {slot : Nat}
    {leaves : List Leaf} (h : ∀ b, checkSharedRow data L slot b leaves = true)
    (leaf : Leaf) (hl : leaf ∈ leaves) :
    (Action.trial slot leaf.column leaf.upper).checked problem data (leaf.cell L) := by
  cases hB : data.blocks[slot]? with
  | none =>
    have hStart := h (false, false, false)
    simp [checkSharedRow, hB] at hStart
  | some B =>
    simp only [checkSharedRow, hB] at h
    obtain ⟨_, _, hLeaves⟩ := withLeaves_sound (h (false, false, false))
    obtain ⟨z, hZ, hReady, _⟩ := hLeaves leaf hl
    apply sound_of_pairs hB hZ hReady
    intro b c hb hc hbc
    obtain ⟨ps, hps, hMembers⟩ := withLeaves_sound (h b)
    obtain ⟨w, hW, _, hp⟩ := hMembers leaf hl
    have he : w = z := Option.some.inj (hW.symm.trans hZ)
    subst w
    exact checkPrepared_sound hps hp c hb hc hbc

end Bolza.KYFiniteReplay.ReplayTrialCheck

#print axioms Bolza.KYFiniteReplay.ReplayTrialCheck.sound

#print axioms Bolza.KYFiniteReplay.ReplayTrialCheck.sound_shared

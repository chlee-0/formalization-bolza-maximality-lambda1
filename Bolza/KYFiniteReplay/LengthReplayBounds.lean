/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.DistortionReplay
import Bolza.KYFiniteReplay.LengthIntervals
import Bolza.KYFiniteReplay.OrderedVertices

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.LengthReplayBounds

open Analytic (Block BlockEnclosure Tables)
open Basic (Bits Cell LengthCell Problem)
open Replay (Action InBlock)
open PaperSkeleton.Theta (Lengths)
open PaperSkeleton.ThetaCoordinates (coordinates)
open scoped BigOperators

def corner (L : LengthCell) (b : Bits) (i : Fin 3) : ℚ :=
  if b.bit i then L.hi i else L.lo i

def normalized (B : Block) (v : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  (v i - B.center i) / (65 / 1000)

/-- The rational upper bound must cover every pair of ordered corners. -/
def PairBounds (B : Block) (L : LengthCell) (upper : ℚ) : Prop :=
  ∀ b c : Bits, Monotone (corner L b) → Monotone (corner L c) →
    (LengthIntervals.polarInterval B.q (normalized B (corner L b))
      (normalized B (corner L c))).hi ≤ upper

private def adjacentOrdered (v : Fin 3 → ℚ) : Prop := v 0 ≤ v 1 ∧ v 1 ≤ v 2

private instance (v : Fin 3 → ℚ) : Decidable (adjacentOrdered v) :=
  inferInstanceAs (Decidable (v 0 ≤ v 1 ∧ v 1 ≤ v 2))

/-- Enumerate the finite corner pairs, skipping pairs with an unordered corner. -/
def checkPairs (B : Block) (L : LengthCell) (upper : ℚ) : Bool :=
  Basic.allBits.all fun b => Basic.allBits.all fun c =>
    decide (adjacentOrdered (corner L b) → adjacentOrdered (corner L c) →
      (LengthIntervals.polarInterval B.q (normalized B (corner L b))
        (normalized B (corner L c))).hi ≤ upper)

theorem pairBounds_of_check {B : Block} {L : LengthCell} {upper : ℚ}
    (h : checkPairs B L upper = true) : PairBounds B L upper := by
  intro b c hb hc
  unfold checkPairs at h
  have hRow := List.all_eq_true.mp h b (Basic.mem_allBits b)
  have hb' : adjacentOrdered (corner L b) :=
    ⟨hb (show (0 : Fin 3) ≤ 1 by decide), hb (show (1 : Fin 3) ≤ 2 by decide)⟩
  have hc' : adjacentOrdered (corner L c) :=
    ⟨hc (show (0 : Fin 3) ≤ 1 by decide), hc (show (1 : Fin 3) ≤ 2 by decide)⟩
  exact (of_decide_eq_true (List.all_eq_true.mp hRow c (Basic.mem_allBits c)))
    hb' hc'

theorem normalized_vertices {L : LengthCell} {B : Block} {l : Lengths}
    (hWidth : 0 < L.width) (hIndex : Monotone L.index) (hOrder : Monotone l.val)
    (hBox : ∀ i, (L.lo i : ℝ) ≤ l.val i ∧ l.val i ≤ (L.hi i : ℝ)) :
    ∃ (bits : Fin 4 → Bits) (w : Fin 4 → ℝ),
      (∀ j, Monotone (corner L (bits j))) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        (fun i => ∑ j, w j * (normalized B (corner L (bits j)) i : ℝ)) = B.xi l := by
  classical
  obtain ⟨v, w, hEnds, hOrder, hw₀, hw₁, hSum⟩ := OrderedVertices.length_vertices
    L l.val hWidth hIndex hOrder hBox
  let bits (j : Fin 4) := Bits.ofFn (fun i => decide (v j i = (L.hi i : ℝ)))
  have hCorner (j : Fin 4) (i : Fin 3) : (corner L (bits j) i : ℝ) = v j i := by
    by_cases hi : v j i = (L.hi i : ℝ)
    · simp [corner, bits, Bits.ofFn_at, hi]
    · simpa [corner, bits, Bits.ofFn_at, hi] using ((hEnds j i).resolve_right hi).symm
  have hOrdered (j : Fin 4) : Monotone (corner L (bits j)) := by
    intro i k hik
    have h : (corner L (bits j) i : ℝ) ≤ (corner L (bits j) k : ℝ) := by
      rw [hCorner j i, hCorner j k]
      exact hOrder j hik
    exact Rat.cast_le.mp h
  let vNorm (j : Fin 4) (i : Fin 3) : ℝ := normalized B (corner L (bits j)) i
  have hNorm (j : Fin 4) (i : Fin 3) :
      vNorm j i = (v j i - (B.center i : ℝ)) / (65 / 1000) := by
    simp only [vNorm, normalized, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, hCorner]
  refine ⟨bits, w, hOrdered, hw₀, hw₁, ?_⟩
  change (fun i => ∑ j, w j * vNorm j i) = B.xi l
  funext i
  simp only [Block.xi, hNorm, ← mul_div_assoc]
  rw [← Finset.sum_div]
  simp only [mul_sub, Finset.sum_sub_distrib, hSum i]
  rw [← Finset.sum_mul, hw₁, one_mul]

theorem length_energy_le {problem : Problem} {Q : Cell} {B : Block} {upper : ℚ}
    (hInBlock : InBlock Q B) (hWidth : 0 < Q.lengths.width)
    (hIndex : Monotone Q.lengths.index) (hPairs : PairBounds B Q.lengths upper)
    (hBlock : BlockEnclosure problem B) :
    ∀ p, problem.admissible p → Q.box.contains (coordinates p) →
      problem.lengthEnergy p ≤ (upper : ℝ) := by
  intro p hp hx
  have hBox (i : Fin 3) : (Q.lengths.lo i : ℝ) ≤ p.lengths.val i ∧
      p.lengths.val i ≤ (Q.lengths.hi i : ℝ) := hx (.inl i)
  obtain ⟨bits, w, hOrdered, hw₀, hw₁, hBarycenter⟩ :=
    normalized_vertices (B := B) (l := p.lengths) hWidth hIndex (problem.ordered p hp) hBox
  obtain ⟨_, _, _, _, hCoeffs⟩ := hBlock
  obtain ⟨a, ha, hLength⟩ := hCoeffs p.lengths (hInBlock.contains p hx)
  let vNorm (j : Fin 4) (i : Fin 3) : ℝ := normalized B (corner Q.lengths (bits j)) i
  have hEval := LengthPolarization.eval_le_of_polar_bounds a.q vNorm w hw₀ hw₁
    (U := (upper : ℝ)) (fun j k =>
      (LengthIntervals.length_pair_le ha (normalized B (corner Q.lengths (bits j)))
        (normalized B (corner Q.lengths (bits k)))).trans
        (Rat.cast_le.mpr (hPairs (bits j) (bits k) (hOrdered j) (hOrdered k))))
  rw [hBarycenter] at hEval
  exact (hLength p.ratios).1.trans hEval

/-- Combine the ordered length pairs with the twist budget for a leaf. -/
theorem checked_distortion {problem : Problem} {data : Tables} {Q : Cell}
    {slot : Nat} {upper lengthUpper : ℚ} {B : Block}
    (hUpper : upper < -1 / 10000) (hLookup : data.blocks[slot]? = some B)
    (hInBlock : InBlock Q B) (hWidth : 0 < Q.lengths.width)
    (hIndex : Monotone Q.lengths.index) (hPairs : PairBounds B Q.lengths lengthUpper)
    (hBudget : lengthUpper - 1 / 12 +
      (∑ i : Fin 3, DistortionReplay.twistUpper (Q.twists i) data.scalars.bolzaRatio) ≤ upper) :
    Action.checked problem data Q (.distortion slot upper) :=
  DistortionReplay.checked_distortion hUpper hLookup hInBlock
    (length_energy_le hInBlock hWidth hIndex hPairs) hBudget

end Bolza.KYFiniteReplay.LengthReplayBounds

#print axioms Bolza.KYFiniteReplay.LengthReplayBounds.length_energy_le
#print axioms Bolza.KYFiniteReplay.LengthReplayBounds.checked_distortion
#print axioms Bolza.KYFiniteReplay.LengthReplayBounds.pairBounds_of_check
#print axioms Bolza.KYFiniteReplay.LengthReplayBounds.normalized_vertices

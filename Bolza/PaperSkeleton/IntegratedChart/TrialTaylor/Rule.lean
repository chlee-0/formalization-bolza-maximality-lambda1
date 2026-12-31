/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Compare
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.RuleFit
import Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-! The real rule nodes of the block rule. The metric uses the
existing `LengthMap` and the trial jets use the existing `TrialRows`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule

open Model Compare
open Bolza.KYFiniteReplay.Analytic (Basis)
open Bolza.PaperSkeleton.IntegratedChart
open Bolza.PaperSkeleton.IntegratedChart.LengthMap

/-- The fixed-point enclosure of the length variable in the node model. -/
def Ne (cc rd : ℤ) (y l : ℝ) : Prop := |2 ^ 40 * l - (cc + rd * y)| ≤ 1

/-- Centre and radius of the block coordinate in units `2⁻⁴⁰`. -/
def center (k : ℕ) : ℤ := ((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) / 1000

def radius : ℤ := 65 * 2 ^ 40 / 1000

def bas (k : ℕ) : Basis :=
  if h : k < 5 then .inl ⟨k, h⟩ else .inr ⟨(k - 5) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The two reflected copies and the square Jacobian factor are in the weight. -/
def nf (s : TrialRows.Piece) (p q : ℝ × ℝ) : Nf :=
  ⟨2 * Program.om s (p.1, q.1) * (p.2 * q.2),
    fun k => (TrialRows.basisJet s (p.1, q.1) (bas k)).1,
    fun k => (TrialRows.basisJet s (p.1, q.1) (bas k)).2.1,
    fun k => (TrialRows.basisJet s (p.1, q.1) (bas k)).2.2⟩

/-- The real cofactors and density in the frame of the length map. -/
def cof (H : HalfLengths) (s : TrialRows.Piece) (x : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (H.G s x (H.Y s x) (H.Y s x) / H.J s x,
    -(H.G s x (H.X s x) (H.Y s x) / H.J s x),
    H.G s x (H.X s x) (H.X s x) / H.J s x, H.J s x)

theorem cof_eq_program (H : HalfLengths) (s : TrialRows.Piece) {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    cof H s x = (Program.C11 H.len s x, Program.C12 H.len s x,
      Program.C22 H.len s x, Program.Jl H.len s x) := by
  obtain ⟨h11, h12, h22⟩ := H.prog_C s hx
  rw [cof, h11, h12, h22, H.prog_Jl]

def tf {n : ℕ} (nd wg : Fin n → ℝ) (s : TrialRows.Piece) (i j : Fin n) : Nf :=
  nf s ((1 + nd i) / 2, wg i / 2) ((1 + nd j) / 2, wg j / 2)

def nC {n : ℕ} (nd wg : Fin n → ℝ) (H : HalfLengths) (s : TrialRows.Piece) :
    List (List ((ℝ × ℝ × ℝ × ℝ) × Nf)) :=
  List.ofFn fun i => List.ofFn fun j =>
    (cof H s ((1 + nd i) / 2, (1 + nd j) / 2), tf nd wg s i j)

def nodes {n : ℕ} (nd wg : Fin n → ℝ) (H : HalfLengths) :
    List ((ℝ × ℝ × ℝ × ℝ) × Nf) :=
  (nC nd wg H (some 0) ++ (nC nd wg H (some 1) ++
    (nC nd wg H (some 2) ++ nC nd wg H none))).flatten

/-- Pointwise data supplied by the four literal node tables, the row runs,
and the normalized residual checks. -/
def EvaluatedBlock (D : Dat4) (ξ : Fin 3 → ℝ) (u : ℕ)
    (n : List ((ℝ × ℝ × ℝ × ℝ) × Nf)) : Prop :=
  ∃ l : List Qn, l.map Prod.fst = n ∧
    (∀ q ∈ l, q.2.ok q.1.1 ∧ 0 ≤ q.1.2.W) ∧ tU l ≤ (u : ℝ) / 2 ^ 100 ∧ EntryBounds D ξ l

/-- Conditional finite comparison for the order-23 rule. The source domain
is the domain of the supplied model evaluation. `hEval` and `hTable`
are to be supplied from the admitted block export. -/
theorem block_rule_of_data {leg : List (Int × Int × Int)} {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => RuleFit.Fit t (nd i) (wg i))
      leg (List.ofFn fun i : Fin 23 => i))
    (H : HalfLengths) {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1)
    {key : Fin 3 → ℕ} (hNe : ∀ i, Ne (center (key i)) radius (ξ i) (H.len i))
    (hLen : ∀ i, |H.len i| ≤ 4) {D : Dat4} {u : ℕ}
    (hEval : (∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1) →
      List.Forall₂ (fun t i => RuleFit.Fit t (nd i) (wg i)) leg (List.ofFn fun i : Fin 23 => i) →
      (∀ i, |ξ i| ≤ 1) → (∀ i, Ne (center (key i)) radius (ξ i) (H.len i)) →
      (∀ i, |H.len i| ≤ 4) → EvaluatedBlock D ξ u (nodes nd wg H))
    (hTable : TableBounds D u) : RuleBound D ξ (nodes nd wg H) := by
  obtain ⟨l, hl, hModel, hU, hEntries⟩ := hEval hn hFit hξ hNe hLen
  rw [← hl]
  exact trial_block hModel hU hEntries hTable

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule

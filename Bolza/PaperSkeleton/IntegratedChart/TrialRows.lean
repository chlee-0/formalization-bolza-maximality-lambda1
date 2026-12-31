/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy
import Bolza.KYFiniteReplay.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The unshifted basis and the 26 ruled integrands of the cuff trials.
The comparison with the native folded-pants trial is a separate step. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialRows

open LengthMap (dot rot)
open LengthMap.Program (ref om Jl C11 C12 C22)
open KYFiniteReplay.Analytic (Basis MatrixEntry)
open scoped BigOperators
open Real

abbrev Plane := ℝ × ℝ
abbrev Piece := Option (Fin 3)

/-- The value and the two frame derivatives, stored in that order. -/
abbrev Jet := ℝ × Plane

private def rotate (i : Fin 3) : Plane → Plane :=
  match i with
  | 0 => id
  | 1 => rot (-1 / 2) (-√3 / 2)
  | _ => rot (-1 / 2) (√3 / 2)

private def P (p : Plane) : ℝ :=
  (-4 * p.2 + 2 * p.2 ^ 2 + 3 * p.2 ^ 2 * (p.2 ^ 2 + 3 * p.1 ^ 2)) / 4

private def Q (p : Plane) : ℝ :=
  p.1 * (3 * (2 * p.2 - 1) + 8 * p.1 ^ 2) / 4

private def T (p : Plane) : ℝ :=
  5 * (1 - p.2 + 2 * p.2 ^ 2 - p.1 ^ 2 - 2 * p.2 * (p.1 ^ 2 + p.2 ^ 2)) / 16

private def seamFactor (p : Plane) : ℝ :=
  ∏ i : Fin 3, (LengthMap.Program.sig ref - dot (LengthMap.Program.n ref i) p)

/-- Evaluate the Bolza polynomial along the two Bolza frame vectors.
The triangle's second vector is its edge direction at every radius. -/
private def polynomialJet (U : Plane → ℝ) (s : Piece) (x : Plane) : Jet :=
  let p := LengthMap.Program.Z ref s x
  let D := fderiv ℝ U p
  (U p, (D (LengthMap.Program.X ref s x), D (LengthMap.Program.Y ref s x)))

private def extension (U : Plane → ℝ) (trace traceDeriv : Fin 3 → ℝ → ℝ)
    (s : Piece) (x : Plane) : Jet :=
  let jet := polynomialJet U s x
  match s with
  | none => jet
  | some j =>
    let edge := polynomialJet U (some j) (x.1, 0)
    let valueGap := trace j x.1 - edge.1
    let slopeGap := traceDeriv j x.1 - edge.2.1
    let χ := (1 - x.2) ^ 3
    (jet.1 + χ * valueGap, (jet.2.1 + χ * slopeGap, jet.2.2 - 3 * (1 - x.2) ^ 2 * valueGap))

private theorem extension_at_cuff (U : Plane → ℝ) (trace traceDeriv : Fin 3 → ℝ → ℝ)
    (j : Fin 3) (r : ℝ) : (extension U trace traceDeriv (some j) (r, 0)).1 = trace j r := by
  simp only [extension, sub_zero, one_pow, one_mul]
  ring

private def cuffData (i : Fin 3) (f : ℝ → ℝ) (j : Fin 3) (r : ℝ) : ℝ :=
  if i = j then f r else 0

private def φ (i : Fin 3) : Piece → Plane → Jet :=
  extension (P ∘ rotate i) (cuffData i fun _ => 1) (fun _ _ => 0)

private def evenMode (i : Fin 3) : Piece → Plane → Jet :=
  extension (Q ∘ rotate i) (cuffData i fun r => cos (π * r))
    (cuffData i fun r => -π * sin (π * r))

private def oddMode (i : Fin 3) : Piece → Plane → Jet :=
  extension (fun p => seamFactor p * T (rotate i p)) (cuffData i fun r => sin (π * r))
    (cuffData i fun r => π * cos (π * r))

/-- Basis on the positive copy. The signs of the odd vectors reverse
on the second copy. -/
def basisJet (s : Piece) (x : Plane) : Basis → Jet
  | .inl i =>
    if h : i.val < 2 then
      if i.val = 0 then (1 / 2 : ℝ) • (φ 1 s x - φ 2 s x)
      else (1 / 4 : ℝ) • ((2 : ℝ) • φ 0 s x - φ 1 s x - φ 2 s x)
    else evenMode ⟨i.val - 2, by have hi := i.isLt; omega⟩ s x
  | .inr i => (1 / 4 : ℝ) • oddMode i s x

theorem evenMode_at_cuff (i j : Fin 3) (r : ℝ) :
    (evenMode i (some j) (r, 0)).1 = if i = j then cos (π * r) else 0 :=
  extension_at_cuff _ _ _ j r

theorem oddMode_at_cuff (i j : Fin 3) (r : ℝ) :
    (oddMode i (some j) (r, 0)).1 = if i = j then sin (π * r) else 0 :=
  extension_at_cuff _ _ _ j r

private def rowPair : MatrixEntry → Basis × Basis
  | .inl e => (.inl e.val.1, .inl e.val.2)
  | .inr e => (.inr e.val.1, .inr e.val.2)

/-- True energy-minus-mass integrand for a same-parity pair.
The factor two accounts for the two reflected copies. -/
def quadraticEntry (l : Fin 3 → ℝ) (e : MatrixEntry) (s : Piece) (x : Plane) : ℝ :=
  let (i, j) := rowPair e
  let a := basisJet s x i
  let b := basisJet s x j
  2 * om s x *
    (C11 l s x * a.2.1 * b.2.1 + C12 l s x * (a.2.1 * b.2.2 + a.2.2 * b.2.1) +
      C22 l s x * a.2.2 * b.2.2 - (383818 / 100000) * Jl l s x * a.1 * b.1)

/-- True integrand for an even mean entry. -/
def meanEntry (l : Fin 3 → ℝ) (i : Fin 5) (s : Piece) (x : Plane) : ℝ :=
  2 * om s x * Jl l s x * (basisJet s x (.inl i)).1

end Bolza.PaperSkeleton.IntegratedChart.TrialRows

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialRows.evenMode_at_cuff
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialRows.oddMode_at_cuff
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialRows.quadraticEntry
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialRows.meanEntry

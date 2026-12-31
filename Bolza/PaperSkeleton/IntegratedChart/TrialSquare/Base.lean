/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-! Four-square coordinates for the two copies of the folded pants.
The reference jets keep their
frame coordinates on both sheets. The reflection sign acts on the odd
basis, so the cofactors are read in the respective transported frames. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base

open TrialRows (Plane Piece Jet basisJet)
open LengthMap (openSq)
open LengthMap.Program (om Jl C11 C12 C22)
open KYFiniteReplay.Analytic (Basis MatrixEntry lowerEntry)
open MeasureTheory

def threshold : ℝ := 383818 / 100000

/-- The open-square integral, summed over the pieces. -/
def Int4 (f : Piece → Plane → ℝ) : ℝ := ∑ s, ∫ x in openSq, f s x

/-- Value and two frame derivatives of a linear combination in one parity block. -/
def blockJet {n : ℕ} (b : Fin n → Basis) (y : Fin n → ℝ) (s : Piece) (x : Plane) : Jet :=
  (∑ i, y i * (basisJet s x (b i)).1,
    (∑ i, y i * (basisJet s x (b i)).2.1, ∑ i, y i * (basisJet s x (b i)).2.2))

/-- In the reflected chart the odd part, including both frame derivatives, changes sign. -/
def sheetJet (reflected : Bool) (y : Basis → ℝ) (s : Piece) (x : Plane) : Jet :=
  let a := blockJet Sum.inl (fun i => y (.inl i)) s x
  let b := blockJet Sum.inr (fun i => y (.inr i)) s x
  if reflected then a - b else a + b

def areaDensity (l : Fin 3 → ℝ) (s : Piece) (x : Plane) : ℝ := om s x * Jl l s x

/-- The symmetric cofactor pairing in the length metric's transported frame. -/
def kinetic (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (a b : Jet) : ℝ :=
  C11 l s x * a.2.1 * b.2.1 + C12 l s x * (a.2.1 * b.2.2 + a.2.2 * b.2.1) +
    C22 l s x * a.2.2 * b.2.2

/-- The shift applies to the value alone. The multiplicity is one on a sheet
and two for a parity block after the two sheets are combined. -/
def shiftedDensity (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (m : ℝ) (a : Jet) (c : ℝ) : ℝ :=
  m * om s x * (kinetic l s x a a - threshold * Jl l s x * (a.1 - c) ^ 2)

def evenShift (l : Fin 3 → ℝ) (y : Fin 5 → ℝ) (c : ℝ) (s : Piece) (x : Plane) : ℝ :=
  shiftedDensity l s x 2 (blockJet Sum.inl y s x) c

def oddUnshifted (l : Fin 3 → ℝ) (y : Fin 3 → ℝ) (s : Piece) (x : Plane) : ℝ :=
  shiftedDensity l s x 2 (blockJet Sum.inr y s x) 0

/-- Lower-triangle storage with symmetric readout within each parity block. -/
def quadratic {n : ℕ} (R : KYFiniteReplay.Analytic.Lower n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, y i * R (lowerEntry i j) * y j

def mean (H : Fin 5 → ℝ) (y : Fin 5 → ℝ) : ℝ := ∑ i, y i * H i

def exactQuadraticRows (l : Fin 3 → ℝ) (e : MatrixEntry) : ℝ :=
  Int4 (TrialRows.quadraticEntry l e)

def exactMeanRows (l : Fin 3 → ℝ) (i : Fin 5) : ℝ :=
  Int4 (TrialRows.meanEntry l i)

end Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.ShortestMatchingReduction
import Bolza.ThetaFamily.Symmetry.ClosedDoubleFamily

/-! The surface of the KY theta point is the sewn double `X(l, lu)`.
The three reductions use the surface part of `Theta.atPoint`: they use
neither the folded quotient spectrum nor the general twist-deformation fields
of `ThetaFamily`. The marked matching and the fitted replay both use the
sewing of `ThetaFamily.Symmetry.ClosedDoubleFamily`.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.AC0070PhysicalFamily

open Model Reference HarmonicModel
open Theta (Lengths Point Triple twist)
open ThetaCoordinates (coordinates)
open RationalBoxes (Box)
open ShortestMatching (Admissible TestFunctions distortionTest level)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open scoped BigOperators

/-- The physical member at normalized twists `u`, using arclength twists `lu`. -/
def atPoint (p : Point) : GenusTwo := closedDoubleFamily p.lengths (twist p)

/-- Read a native arclength twist in the coordinates used by the replay. -/
def pointOfTwists (l : Lengths) (t : Triple) : Point := ⟨l, fun i => t i / l.val i⟩

theorem twist_pointOfTwists (l : Lengths) (t : Triple) : twist (pointOfTwists l t) = t := by
  funext i
  change l.val i * (t i / l.val i) = t i
  rw [mul_comm, div_mul_cancel₀ _ (l.property i).ne']

theorem atPoint_pointOfTwists (l : Lengths) (t : Triple) :
    atPoint (pointOfTwists l t) = closedDoubleFamily l t := by
  exact congrArg (closedDoubleFamily l) (twist_pointOfTwists l t)

/-- Compact reduction on the sewn double, with the original admissibility predicate. -/
def CompactReduction : Prop :=
  ∀ Y : GenusTwo, level ≤ lambda1 Y.val →
    ∃ p : Point, Admissible p ∧ Isometric Y.val (atPoint p).val

/-- Both decisions of the original finite comparison, with Rayleigh on the sewn double. -/
structure FiniteComparison (tests : TestFunctions) : Prop where
  boxes : ∃ cells : List Box,
    (∀ p, Admissible p → ∃ Q ∈ cells, Q.contains (coordinates p)) ∧
    ∀ Q ∈ cells,
      (∀ p, Admissible p → Q.contains (coordinates p) → distortionTest tests p < -1 / 10000) ∨
      ∃ z : Fin 5 → ℤ, z ≠ 0 ∧ ∀ p, Admissible p → Q.contains (coordinates p) →
        tests.trialDeficit p z < -(1 / 10000 : ℝ) * ∑ i, (z i : ℝ) ^ 2
  rayleigh : ∀ p, Admissible p → level ≤ lambda1 (atPoint p).val →
    ∀ z, 0 ≤ tests.trialDeficit p z

/-- The distortion test and the harmonic chart read the same sewn double. -/
def ChartReduction (B : BolzaWitness) (chart : HarmonicChart B) (tests : TestFunctions) : Prop :=
  ∀ p, Admissible p → distortionTest tests p < 0 →
    ∃ F, Isometric (atPoint p).val (chart.member F).val ∧ wpNorm B F < 3 / 10

end Bolza.PaperSkeleton.KYGlobal.AC0070PhysicalFamily

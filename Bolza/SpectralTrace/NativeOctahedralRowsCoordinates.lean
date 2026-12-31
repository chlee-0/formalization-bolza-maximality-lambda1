/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeOctahedralRowsSphere
public import Bolza.NativeRotationCoordinates
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Stereographic coordinates of the branch action in sector order (Z, X, Y). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeOctahedralRowsCoordinates

open Complex Topology GluedCurve GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open BolzaTriangleGeometrySphereAction (branch_surjective)
open NativeOctahedralRowsSphere
open NativeTraceCovariance (axes trialSign coordinates_action)
open NativeQuarterCovariance (framePerm frameSign coordinates_quarter_apply)
open SphereMarking (lineHomeomorph line_formula)
open BranchProjection (branch)

def sphereCoords (z : OnePoint ℂ) : Fin 3 → ℝ :=
  ![(lineHomeomorph z).val 2, (lineHomeomorph z).val 0, (lineHomeomorph z).val 1]

def positiveMark : Fin 3 → OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (I : OnePoint ℂ)]

theorem sphereCoords_positiveMark (i : Fin 3) :
    sphereCoords (positiveMark i) = Pi.basisFun ℝ (Fin 3) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [positiveMark, sphereCoords, line_formula, BranchTrial.sphereX,
      BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq, Pi.single_apply]

theorem sphereCoords_branch (p : Space) :
    sphereCoords (branch p) = SphereGeneratorAction.coordinates p := rfl

/-- Evaluate the DL1 branch formulas using the checked stereographic
generator calculations, including the exceptional points. -/
theorem generatorSphereMap_rows (g : Generator) (z : OnePoint ℂ) (i : Fin 3) :
    sphereCoords (generatorSphereMap g z) i = trialSign g i * sphereCoords z (axes g i) := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [generatorSphereMap_branch, sphereCoords_branch, sphereCoords_branch]
  exact coordinates_action g p i

theorem quarterSphereMap_rows (z : OnePoint ℂ) (i : Fin 3) :
    sphereCoords (OnePoint.map (fun w : ℂ => I * w) z) i =
      frameSign i * sphereCoords z (framePerm i) := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [← NativeDeckLiftCoordinates.quarter_branch, sphereCoords_branch, sphereCoords_branch]
  exact coordinates_quarter_apply p i

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

theorem reduced_generator_rows (g : Generator) (d : deckQuotient)
    (hd : curveDeckAction B d = g.homeomorph) (z : OnePoint ℂ) (i : Fin 3) :
    sphereCoords (reducedSphereAction B (reduceDeck d) z) i =
      trialSign g i * sphereCoords z (axes g i) := by
  rw [reducedSphereAction_generator B g d hd, generatorSphereMap_rows]

theorem reduced_quarter_rows (q : deckQuotient)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) (z : OnePoint ℂ) (i : Fin 3) :
    sphereCoords (reducedSphereAction B (reduceDeck q) z) i =
      frameSign i * sphereCoords z (framePerm i) := by
  rw [reducedSphereAction_quarter B q hq, quarterSphereMap_rows]

end Bolza.SpectralTrace.NativeOctahedralRowsCoordinates

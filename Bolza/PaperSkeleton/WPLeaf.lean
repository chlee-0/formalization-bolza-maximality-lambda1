/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ThetaCoordinates
public import Bolza.PaperSkeleton.HarmonicModel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.WPLeaf
open Model Theta ThetaCoordinates RationalBoxes Reference HarmonicModel

def bolzaLength : ℝ := 2 * Real.arcosh (1 + Real.sqrt 2)
def bolzaRatio : ℝ := Real.arcosh ((5 + 4 * Real.sqrt 2) / 7) / bolzaLength

inductive CenteredKind
  | first | second | third

def CenteredKind.width : CenteredKind → ℝ × ℝ
  | .first => (1/50, 56034/1942225)
  | .second => (3/100, 203049/8558500)
  | .third => (1/20, 45771/3206800)

def InCenteredBox (k : CenteredKind) (p : Point) : Prop :=
  ∀ i, |p.lengths.val i - bolzaLength| ≤ k.width.1 ∧
    |p.ratios i - bolzaRatio| ≤ k.width.2

structure CenteredRecord where
  kind : CenteredKind
  innerBox : Box

/-- Cell bounds for the composite map. Core cells are used on both hexagons;
the two collar entries are the two signs in the mirror-hexagon calculation. -/
structure CoreCell where
  area : ℚ
  mu : ℚ
structure CollarCell where
  area : ℚ
  plus : ℚ
  minus : ℚ

structure CompositeRecord where
  center : Fin 3 → ℚ
  eta : ℚ
  offsetLo : Fin 3 → ℚ
  offsetHi : Fin 3 → ℚ
  innerBox : Box
  core : List CoreCell
  collar : List CollarCell
  k : ℚ
  gateUpper : ℚ

def CompositeRecord.massSq (r : CompositeRecord) : ℝ :=
  2 * (2 * (r.core.map (fun c => (c.area : ℝ) * (c.mu : ℝ)^2)).sum +
    (r.collar.map (fun c => (c.area : ℝ) * ((c.plus : ℝ)^2 + (c.minus : ℝ)^2))).sum)

def CompositeRecord.weightedMassSq (r : CompositeRecord) (rho : ℝ) : ℝ :=
  let contribution (mu : ℝ) := mu^2 / (1 - rho^2 * mu^2)
  2 * (2 * (r.core.map (fun c => (c.area : ℝ) * contribution c.mu)).sum +
    (r.collar.map
      (fun c => (c.area : ℝ) * (contribution c.plus + contribution c.minus))).sum)

def chartGate (rho m N : ℝ) : ℝ := (m + 3 * N / rho) / (1 + m / (3 * N * rho))

def InCompositeBox (r : CompositeRecord) (p : Point) : Prop :=
  ∀ i, |p.lengths.val i - r.center i| ≤ (r.eta : ℝ) ∧
    (r.offsetLo i : ℝ) ≤ p.ratios i - bolzaRatio ∧ p.ratios i - bolzaRatio ≤ (r.offsetHi i : ℝ)

def CompositeRecord.validNumbers (r : CompositeRecord) : Prop :=
  0 ≤ r.k ∧ r.k < 1/3 ∧ (r.gateUpper : ℝ) < radius

/-- Geometric meaning of a Bolza leaf. The positive-norm branch is linked by
an actual isometry to the chart member. Zero means the Bolza source itself. -/
def ReachesBall (T : ThetaFamily) (B : BolzaWitness) (chart : HarmonicChart B)
    (p : Point) : Prop :=
  Isometric (atPoint T p).val (surface B) ∨
    ∃ F, 0 < wpNorm B F ∧ wpNorm B F ≤ radius ∧
      Isometric (atPoint T p).val (chart.member F).val

def CenteredChart (T : ThetaFamily) (B : BolzaWitness) (chart : HarmonicChart B) : Prop :=
  ∀ k p, InCenteredBox k p → ReachesBall T B chart p

def CompositeChart (T : ThetaFamily) (B : BolzaWitness) (chart : HarmonicChart B)
    (records : List CompositeRecord) : Prop :=
  ∀ r ∈ records, r.validNumbers → ∀ p,
    InCompositeBox r p → ReachesBall T B chart p

def BolzaComparison (T : ThetaFamily) (B : BolzaWitness) (p : Point) : Prop :=
  lambda1 (atPoint T p).val < lambda1 (surface B) ∨
    Isometric (atPoint T p).val (surface B)

def ThetaWP (T : ThetaFamily) (B : BolzaWitness) : Prop :=
  ∀ k p, InCenteredBox k p → BolzaComparison T B p

def ThetaComposite (T : ThetaFamily) (B : BolzaWitness)
    (records : List CompositeRecord) : Prop :=
  ∀ r ∈ records, r.validNumbers → ∀ p,
    InCompositeBox r p → BolzaComparison T B p

theorem comparison_of_chart {T : ThetaFamily} {B : BolzaWitness} {chart : HarmonicChart B}
    (spectrum : IsometricSpectrum) (ball : BolzaBall B chart)
    {p : Point} (h : ReachesBall T B chart p) : BolzaComparison T B p := by
  rcases h with h | ⟨F, hpos, hrad, hi⟩
  · exact Or.inr h
  · exact Or.inl ((spectrum _ _ hi).trans_lt (ball F hpos hrad))

theorem theta_wp {T : ThetaFamily} {B : BolzaWitness} {chart : HarmonicChart B}
    (spectrum : IsometricSpectrum) (ball : BolzaBall B chart)
    (geometry : CenteredChart T B chart) : ThetaWP T B :=
  fun k p hp => comparison_of_chart spectrum ball (geometry k p hp)

theorem theta_composite {T : ThetaFamily} {B : BolzaWitness} {chart : HarmonicChart B}
    {records : List CompositeRecord} (spectrum : IsometricSpectrum) (ball : BolzaBall B chart)
    (geometry : CompositeChart T B chart records) : ThetaComposite T B records :=
  fun r hr hg p hp => comparison_of_chart spectrum ball (geometry r hr hg p hp)

end Bolza.PaperSkeleton.WPLeaf

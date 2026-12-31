/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.WPLeaf

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.Chart
open Model Theta Reference HarmonicModel
open WPLeaf (InCenteredBox InCompositeBox CompositeRecord)

def ReachesBall (S : Lengths → Triple → GenusTwo) (B : BolzaWitness) (chart : HarmonicChart B)
    (p : Point) : Prop :=
  Isometric (S p.lengths (twist p)).val (surface B) ∨
    ∃ F, 0 < wpNorm B F ∧ wpNorm B F ≤ radius ∧
      Isometric (S p.lengths (twist p)).val (chart.member F).val

def CenteredChart (S : Lengths → Triple → GenusTwo) (B : BolzaWitness)
    (chart : HarmonicChart B) : Prop :=
  ∀ k p, InCenteredBox k p → ReachesBall S B chart p

def CompositeChart (S : Lengths → Triple → GenusTwo) (B : BolzaWitness) (chart : HarmonicChart B)
    (records : List CompositeRecord) : Prop :=
  ∀ r ∈ records, r.validNumbers → ∀ p, InCompositeBox r p → ReachesBall S B chart p

def BolzaComparison (S : Lengths → Triple → GenusTwo) (B : BolzaWitness) (p : Point) : Prop :=
  lambda1 (S p.lengths (twist p)).val < lambda1 (surface B) ∨
    Isometric (S p.lengths (twist p)).val (surface B)

theorem comparison_of_chart {S : Lengths → Triple → GenusTwo}
    {B : BolzaWitness} {chart : HarmonicChart B}
    (spectrum : IsometricSpectrum) (ball : BolzaBall B chart)
    {p : Point} (h : ReachesBall S B chart p) : BolzaComparison S B p := by
  rcases h with h | ⟨F, hpos, hrad, hi⟩
  · exact Or.inr h
  · exact Or.inl ((spectrum _ _ hi).trans_lt (ball F hpos hrad))

end Bolza.PaperSkeleton.SurfaceTheta.Chart

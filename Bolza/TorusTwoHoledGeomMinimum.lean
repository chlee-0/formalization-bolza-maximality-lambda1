/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLengths
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomMinimum

open Set Real
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLengths (exists_min_length_simpleGeodesic)

variable {S : GenusTwo}

/-- Simple geodesics disjoint from the fixed separator. -/
def alphaFamily (c₀ : SimpleGeodesic S.val) : Set (SimpleGeodesic S.val) :=
  {α | Disjoint (range α.path) (range c₀.path)}

/-- Disjointness excludes each boundary cuff
itself since a simple geodesic has nonempty trace. -/
def betaFamily (c₀ α : SimpleGeodesic S.val) : Set (SimpleGeodesic S.val) :=
  {β | β ∈ alphaFamily c₀ ∧ Disjoint (range β.path) (range α.path) ∧
    IsPreconnected (range β.path)ᶜ}

/-- Existence of an interior simple geodesic on the cut along the nonseparating
central cuff. This is the nonemptiness part of the first minimum. -/
def AlphaFamilyNonempty : Prop :=
  ∀ (S : GenusTwo) (c₀ : SimpleGeodesic S.val),
    IsPreconnected (range c₀.path)ᶜ → (alphaFamily c₀).Nonempty

/-- The connected interior after cutting along both nonseparating cuffs.
This isolates the connectivity part of the double-cut step. -/
def DoubleCutConnected : Prop :=
  ∀ (S : GenusTwo) (c₀ α : SimpleGeodesic S.val),
    IsPreconnected (range c₀.path)ᶜ → IsPreconnected (range α.path)ᶜ →
    α ∈ alphaFamily c₀ → IsPreconnected (range c₀.path ∪ range α.path)ᶜ

/-- A planar model of a compact sphere with four boundary circles. -/
def fourHoledRegion : Set ThinPartFermi.Plane :=
  {p | ‖p‖ ≤ 4 ∧ (1 / 2 : ℝ) ≤ ‖p - (-2, 0)‖ ∧
    (1 / 2 : ℝ) ≤ ‖p‖ ∧ (1 / 2 : ℝ) ≤ ‖p - (2, 0)‖}

/-- The open four-holed sphere arising from the second cut, with the connectedness
assertion retained as a separate small obligation. -/
def DoubleCutFourHoled : Prop :=
  ∀ (S : GenusTwo) (c₀ α : SimpleGeodesic S.val),
    IsPreconnected (range c₀.path)ᶜ → IsPreconnected (range α.path)ᶜ →
    α ∈ alphaFamily c₀ →
    Nonempty (↥((range c₀.path ∪ range α.path)ᶜ) ≃ₜ ↥(interior fourHoledRegion))

/-- Once the double cut is connected, exhibit a simple partition curve
separating the two alpha banks. -/
def BetaFamilyNonempty : Prop :=
  ∀ (S : GenusTwo) (c₀ α : SimpleGeodesic S.val),
    α ∈ alphaFamily c₀ → IsPreconnected (range c₀.path ∪ range α.path)ᶜ →
    (betaFamily c₀ α).Nonempty

theorem exists_alpha_minimum (c₀ : SimpleGeodesic S.val) (h : (alphaFamily c₀).Nonempty) :
    ∃ α ∈ alphaFamily c₀, ∀ γ ∈ alphaFamily c₀, α.length ≤ γ.length :=
  exists_min_length_simpleGeodesic S.val _ h

theorem exists_beta_minimum (c₀ α : SimpleGeodesic S.val) (h : (betaFamily c₀ α).Nonempty) :
    ∃ β ∈ betaFamily c₀ α, ∀ γ ∈ betaFamily c₀ α, β.length ≤ γ.length :=
  exists_min_length_simpleGeodesic S.val _ h

theorem halfCosh_le_of_length_le {γ δ : SimpleGeodesic S.val} (h : γ.length ≤ δ.length) :
    cosh (γ.length / 2) ≤ cosh (δ.length / 2) :=
  cosh_strictMonoOn.monotoneOn (half_pos γ.positive).le (half_pos δ.positive).le
    (div_le_div_of_nonneg_right h zero_le_two)

/-- Length comparison for the minimizing family. -/
theorem alpha_le_beta (c₀ α β : SimpleGeodesic S.val)
    (hmin : ∀ γ ∈ alphaFamily c₀, α.length ≤ γ.length) (hβ : β ∈ betaFamily c₀ α) :
    cosh (α.length / 2) ≤ cosh (β.length / 2) :=
  halfCosh_le_of_length_le (hmin β hβ.1)

/-- With a closed cap on the central cuff, its half-length cosine is allowed
to equal the endpoint. -/
theorem central_halfCosh (c₀ : SimpleGeodesic S.val)
    (hcap : c₀.length ≤ 2 * arcosh (72 / 25)) :
    1 < cosh (c₀.length / 2) ∧ cosh (c₀.length / 2) ≤ 72 / 25 := by
  have hnonneg : 0 ≤ arcosh (72 / 25) := by
    linarith only [hcap, c₀.positive]
  constructor
  · have h : cosh 0 < cosh (c₀.length / 2) :=
      cosh_strictMonoOn (show (0 : ℝ) ≤ 0 from le_rfl) (half_pos c₀.positive).le
        (half_pos c₀.positive)
    simpa only [cosh_zero] using h
  · rw [← cosh_arcosh (by norm_num : (1 : ℝ) ≤ 72 / 25)]
    exact cosh_strictMonoOn.monotoneOn (half_pos c₀.positive).le hnonneg
      (by linarith only [hcap])

/-- Contradicting the closed lower bound on alpha's half-length cosine
gives a strict length bound, even at the closed cap for the central cuff. -/
theorem strict_length_of_not_large_halfCosh (α : SimpleGeodesic S.val)
    (h : ¬ (72 / 25 : ℝ) ≤ cosh (α.length / 2)) :
    α.length < 2 * arcosh (72 / 25) := by
  by_contra! hlen
  apply h
  rw [← cosh_arcosh (by norm_num : (1 : ℝ) ≤ 72 / 25)]
  exact cosh_strictMonoOn.monotoneOn (arcosh_pos (by norm_num : (1 : ℝ) < 72 / 25)).le (half_pos α.positive).le
    (by linarith only [hlen])

end Bolza.TorusTwoHoledGeomMinimum

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
public import Bolza.BranchProjection

/-! Descend the exact marked curve action through the actual branch projection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometrySphereAction

open Topology GluedCurve
open Bolza.BranchProjection (branch branch_continuous branch_even quotientHomeomorph)
open Bolza.HyperellipticQuotient (projection projection_surjective descend descend_continuous)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open Bolza.R2FMetricTransport.Base (BiholomorphicComparison)
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient (deckQuotient centralTurn)
open Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

theorem branch_surjective : Function.Surjective branch :=
  quotientHomeomorph.surjective.comp projection_surjective

theorem branch_move_even (a : deckQuotient) (p : Space) :
    branch (curveDeckAction B a (GlobalReciprocal.hyperelliptic p)) =
      branch (curveDeckAction B a p) := by
  rw [curveDeckAction_commutes_hyperelliptic, branch_even]

def sphereMove (a : deckQuotient) : OnePoint ℂ → OnePoint ℂ :=
  descend (branch ∘ curveDeckAction B a) (branch_move_even B a) ∘ quotientHomeomorph.symm

theorem sphereMove_branch (a : deckQuotient) (p : Space) :
    sphereMove B a (branch p) = branch (curveDeckAction B a p) := by
  change descend (branch ∘ curveDeckAction B a) (branch_move_even B a)
    (quotientHomeomorph.symm (quotientHomeomorph (projection p))) = _
  rw [quotientHomeomorph.symm_apply_apply] <;> rfl

theorem sphereMove_continuous (a : deckQuotient) : Continuous (sphereMove B a) :=
  (descend_continuous _ _ (branch_continuous.comp (curveDeckAction B a).continuous)).comp
    quotientHomeomorph.symm.continuous

theorem sphereMove_one (z : OnePoint ℂ) : sphereMove B 1 z = z := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [sphereMove_branch, map_one] <;> rfl

theorem sphereMove_mul (a b : deckQuotient) (z : OnePoint ℂ) :
    sphereMove B (a * b) z = sphereMove B a (sphereMove B b z) := by
  obtain ⟨p, rfl⟩ := branch_surjective z
  simp only [sphereMove_branch, map_mul, Homeomorph.mul_apply]

/-- The same generated action on the branch-coordinate sphere. -/
def sphereAction : deckQuotient →* (OnePoint ℂ ≃ₜ OnePoint ℂ) where
  toFun a :=
    { toFun := sphereMove B a
      invFun := sphereMove B a⁻¹
      left_inv := fun z => by rw [← sphereMove_mul, inv_mul_cancel, sphereMove_one]
      right_inv := fun z => by rw [← sphereMove_mul, mul_inv_cancel, sphereMove_one]
      continuous_toFun := sphereMove_continuous B a
      continuous_invFun := sphereMove_continuous B a⁻¹ }
  map_one' := Homeomorph.ext (sphereMove_one B)
  map_mul' a b := Homeomorph.ext (sphereMove_mul B a b)

theorem sphereAction_branch (a : deckQuotient) (p : Space) :
    sphereAction B a (branch p) = branch (curveDeckAction B a p) :=
  sphereMove_branch B a p

theorem sphereAction_centralTurn : sphereAction B centralTurn = 1 := by
  apply Homeomorph.ext
  intro z
  obtain ⟨p, rfl⟩ := branch_surjective z
  rw [sphereAction_branch, centralTurn_acts_as_hyperelliptic, branch_even] <;> rfl

end Bolza.SpectralTrace.BolzaTriangleGeometrySphereAction

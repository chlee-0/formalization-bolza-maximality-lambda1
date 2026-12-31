/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftCoordinates
public import Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
public import Bolza.R2EOctagonBelyiSide.Deck
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact quarter and negation lifts through the marked degree-eight cover. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftCyclic

open Complex Topology GluedCurve
open scoped UpperHalfPlane
open Bolza.R2CCyclicCoverIdentification (betaC)
open Bolza.R2EOctagonBelyiSide.Action (XOct pOct r rotation)
open Bolza.R2EOctagonBelyiSide.Character (q q_generator)
open Bolza.R2EOctagonBelyiSide.Deck (q_smul_pOct)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient betaOct)
open Bolza.R2FMetricTransport (geometry)
open Bolza.R2FMetricTransport.Base (BiholomorphicComparison)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient (deckQuotient deckProjection centralTurn)
open Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
open Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic (exists_deck_of_beta_preserving)
open Bolza.SpectralTrace.NativeDeckLiftCoordinates

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

/-- All maps over the degree-eight marked map lift into the geometric deck group,
using its actual centre rotation. -/
theorem exists_lift_of_betaC_preserving (F : Space → Space) (hf : Continuous F)
    (hF : betaC ∘ F = betaC) :
    ∃ a : deckQuotient, ⇑(curveDeckAction B a) = F := by
  let f : XOct → XOct := B.homeomorph.symm ∘ F ∘ B.homeomorph
  have hf' : Continuous f := B.homeomorph.symm.continuous.comp (hf.comp B.homeomorph.continuous)
  have hp (x : XOct) : betaOct N (f x) = betaOct N x := by
    change (octagonQuotient N).beta (f x) = (octagonQuotient N).beta x
    rw [← congrFun B.beta_comp (f x), ← congrFun B.beta_comp x]
    change betaC (B.homeomorph (B.homeomorph.symm (F (B.homeomorph x)))) = _
    rw [B.homeomorph.apply_symm_apply]
    exact congrFun hF (B.homeomorph x)
  obtain ⟨g, hg⟩ := exists_deck_of_beta_preserving N f hf' hp
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (q_generator g)
  let rot : orientedGroup := ⟨rotation, Subgroup.subset_closure (by simp)⟩
  refine ⟨deckProjection (rot ^ k), funext (fun p => ?_)⟩
  obtain ⟨z, rfl⟩ :=
    Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction.curve_projection_surjective
      (G := geometry B) B.homeomorph (fun _ => rfl) p
  rw [curveDeckAction_projection]
  have he := hg (pOct z)
  rw [← map_zpow, q_smul_pOct] at he
  have hval : ((rot ^ k : orientedGroup) : ℍ ≃ᵢ ℍ) =
      ((r ^ k : Bolza.R2EOctagonBelyiSide.Action.triangleGroup) : ℍ ≃ᵢ ℍ) := by
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow] <;> rfl
  change B.homeomorph (pOct (((rot ^ k : orientedGroup) : ℍ ≃ᵢ ℍ) z)) = F (B.homeomorph (pOct z))
  rw [hval, ← he]
  exact B.homeomorph.apply_symm_apply _

theorem quarter_betaC : betaC ∘ GlobalQuarter.homeomorph = betaC := by
  funext p
  change OnePoint.map (fun z : ℂ => z ^ 4) (BranchProjection.branch (GlobalQuarter.homeomorph p)) = _
  rw [quarter_branch]
  change OnePoint.map (fun z : ℂ => z ^ 4)
      (OnePoint.map (fun z : ℂ => I * z) (BranchProjection.branch p)) =
    OnePoint.map (fun z : ℂ => z ^ 4) (BranchProjection.branch p)
  generalize BranchProjection.branch p = x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [OnePoint.map_some, mul_pow]
    have hi : I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, I_sq]
      norm_num
    rw [hi, one_mul]

theorem negation_betaC : betaC ∘ GlobalNegation.homeomorph = betaC := by
  funext p
  change OnePoint.map (fun z : ℂ => z ^ 4) (BranchProjection.branch (GlobalNegation.homeomorph p)) = _
  rw [negation_branch]
  change OnePoint.map (fun z : ℂ => z ^ 4)
      (OnePoint.map (fun z : ℂ => -z) (BranchProjection.branch p)) =
    OnePoint.map (fun z : ℂ => z ^ 4) (BranchProjection.branch p)
  generalize BranchProjection.branch p = x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [OnePoint.map_some]
    rw [show (-z) ^ 4 = z ^ 4 by ring]

theorem exists_quarter_lift :
    ∃ a : deckQuotient, curveDeckAction B a = GlobalQuarter.homeomorph ∧ a ^ 4 = centralTurn := by
  obtain ⟨a, ha⟩ :=
    exists_lift_of_betaC_preserving B GlobalQuarter.homeomorph GlobalQuarter.homeomorph.continuous
      quarter_betaC
  have h : curveDeckAction B a = GlobalQuarter.homeomorph := Homeomorph.ext (congrFun ha)
  refine ⟨a, h, curveDeckAction_injective B ?_⟩
  rw [map_pow, h]
  apply Homeomorph.ext
  intro p
  rw [centralTurn_acts_as_hyperelliptic B p, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  simp only [pow_two, Homeomorph.mul_apply]
  exact GlobalQuarter.quarter_fourth p

theorem exists_negation_lift :
    ∃ a : deckQuotient, curveDeckAction B a = GlobalNegation.homeomorph := by
  obtain ⟨a, ha⟩ :=
    exists_lift_of_betaC_preserving B GlobalNegation.homeomorph GlobalNegation.homeomorph.continuous
      negation_betaC
  exact ⟨a, Homeomorph.ext (congrFun ha)⟩

end Bolza.SpectralTrace.NativeDeckLiftCyclic

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic
import Bolza.R2EOctagonBelyiSide.MidpointFiber
import Bolza.GlobalReflection

/-! A reflected Belyi comparison that fixes the marked midpoint has
the literal conjugation action on the branch sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedAxisReflection

open Topology GluedCurve
open scoped UpperHalfPlane ComplexConjugate
open R2CCyclicCoverIdentification (betaC)
open R2EOctagonBelyiSide.Action (XOct pOct r h)
open R2EOctagonBelyiSide.Points (midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient betaOct)
open R2EOctagonBelyiSide.Character (q q_halfTurn)
open R2EOctagonBelyiSide.Deck (DeckGroup q_smul_pOct)
open R2EOctagonBelyiSide.MidpointFiber (midpoint_stabilizer)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryHyperelliptic
  (exists_deck_of_beta_preserving fourth_rotation_projects)
open BranchProjection (branch affineX)
open GlobalReflection (lineAction)

local notation "C" => GlobalReflection.homeomorph

private theorem beta_reflection (p : Space) : betaC (C p) = lineAction (betaC p) := by
  change OnePoint.map (fun z : ℂ => z ^ 4) (branch (GlobalReflection.reflection p)) =
    lineAction (OnePoint.map (fun z : ℂ => z ^ 4) (branch p))
  rw [GlobalReflection.branch_action]
  generalize branch p = x
  induction x using OnePoint.rec with
  | infty => simp only [GlobalReflection.lineAction_infty, OnePoint.map_infty]
  | coe z => simp only [GlobalReflection.lineAction_coe, OnePoint.map_some, map_pow]

private theorem lineAction_involutive (x : OnePoint ℂ) : lineAction (lineAction x) = x := by
  induction x using OnePoint.rec with
  | infty => simp only [GlobalReflection.lineAction_infty]
  | coe z => simp only [GlobalReflection.lineAction_coe, Complex.conj_conj]

private theorem eastPoint_fixed : C OctagonMarkedDeveloping.eastPoint =
    OctagonMarkedDeveloping.eastPoint := by
  change GlobalReflection.reflection OctagonMarkedDeveloping.eastPoint =
    OctagonMarkedDeveloping.eastPoint
  unfold OctagonMarkedDeveloping.eastPoint
  rw [GlobalReflection.restriction]
  apply congrArg (inclusion false)
  apply Subtype.ext
  apply Prod.ext <;> simp [GlobalReflection.affine, GlobalReflection.ambient]

private theorem eq_eastPoint_of_branch {p : Space} (hp : branch p = ((1 : ℂ) : OnePoint ℂ)) :
    p = OctagonMarkedDeveloping.eastPoint := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [BranchProjection.branch_first, OnePoint.coe_eq_coe] at hp
    change a.val.1 = 1 at hp
    have ha := R2CCyclicCoverIdentification.affine_square a
    have hy : a.val.2 = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn (by simpa [hp] using ha)
    unfold OctagonMarkedDeveloping.eastPoint
    exact congrArg (inclusion false) (Subtype.ext (Prod.ext hp hy))
  · rw [BranchProjection.branch_infinity] at hp
    exact (OnePoint.coe_ne_infty (1 : ℂ) hp.symm).elim

private theorem midpoint_deck_branch {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (g : DeckGroup)
    (hg : g • pOct midpoint = pOct midpoint) (x : XOct) :
    branch (F.homeomorph (g • x)) = branch (F.homeomorph x) := by
  have hm : g ∈ MulAction.stabilizer DeckGroup (pOct midpoint) :=
    MulAction.mem_stabilizer_iff.mpr hg
  rw [midpoint_stabilizer, Subgroup.mem_zpowers_iff] at hm
  obtain ⟨k, rfl⟩ := hm
  have hf (y : XOct) : branch (F.homeomorph (q h • y)) = branch (F.homeomorph y) := by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
    have he : q h • pOct z =
        pOct ((R2EOctagonBelyiSide.Action.rotation ^ 4) z) := by
      rw [q_halfTurn, ← map_pow, q_smul_pOct, Subgroup.coe_pow]
      rfl
    change branch (F.homeomorph (q h • pOct z)) = branch (F.homeomorph (pOct z))
    rw [he, fourth_rotation_projects N F.homeomorph F.beta_comp, BranchProjection.branch_even]
  have hPow (n : ℕ) (y : XOct) :
      branch (F.homeomorph (q h ^ n • y)) = branch (F.homeomorph y) := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, hf, ih]
  rcases k with n | n
  · have hn : (q h) ^ (Int.ofNat n) = (q h) ^ n := zpow_natCast _ _
    rw [hn]
    exact hPow n x
  · rw [zpow_negSucc]
    have hins : (q h)⁻¹ = q h := by
      have ht : q h * q h = 1 := by rw [← pow_two, ← map_pow,
        R2EOctagonBelyiSide.Action.h_pow_two, map_one]
      exact (eq_inv_of_mul_eq_one_right ht).symm
    rw [← inv_pow, hins]
    exact hPow (n + 1) x

/-- It is enough to realize the arithmetic reflection on the octagon
quotient and verify its normalized Belyi conjugation. The residual
deck choice at the midpoint has trivial branch action. -/
theorem branch_reflection_of_beta {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ))
    (D : XOct → XOct) (hD : Continuous D) (hfix : D (pOct midpoint) = pOct midpoint)
    (hβ : ∀ x, betaOct N (D x) = lineAction (betaOct N x)) (x : XOct) :
    branch (F.homeomorph (D x)) = lineAction (branch (F.homeomorph x)) := by
  let J : XOct → XOct := F.homeomorph.symm ∘ C ∘ F.homeomorph ∘ D
  have hJ : Continuous J :=
    F.homeomorph.symm.continuous.comp
      (GlobalReflection.homeomorph.continuous.comp (F.homeomorph.continuous.comp hD))
  have hJβ (y : XOct) : betaOct N (J y) = betaOct N y := by
    change (octagonQuotient N).beta (J y) = (octagonQuotient N).beta y
    rw [← congrFun F.beta_comp (J y)]
    change betaC (F.homeomorph (F.homeomorph.symm (C (F.homeomorph (D y))))) = betaOct N y
    have hb : betaC (F.homeomorph (D y)) = betaOct N (D y) := congrFun F.beta_comp (D y)
    rw [F.homeomorph.apply_symm_apply, beta_reflection, hb, hβ, lineAction_involutive]
  obtain ⟨g, hg⟩ := exists_deck_of_beta_preserving N J hJ hJβ
  have hJmid : J (pOct midpoint) = pOct midpoint := by
    change F.homeomorph.symm (C (F.homeomorph (D (pOct midpoint)))) = _
    have he := eq_eastPoint_of_branch hm
    rw [hfix, he, eastPoint_fixed, ← he, F.homeomorph.symm_apply_apply]
  have hgmid := (hg (pOct midpoint)).symm.trans hJmid
  have hx := midpoint_deck_branch F g hgmid x
  rw [← hg x] at hx
  change branch (F.homeomorph (F.homeomorph.symm (C (F.homeomorph (D x))))) = _ at hx
  rw [F.homeomorph.apply_symm_apply] at hx
  change branch (GlobalReflection.reflection (F.homeomorph (D x))) = _ at hx
  rw [GlobalReflection.branch_action] at hx
  exact (lineAction_involutive _).symm.trans (congrArg lineAction hx)

end Bolza.KYBall.OctagonMarkedAxisReflection

#print axioms Bolza.KYBall.OctagonMarkedAxisReflection.branch_reflection_of_beta

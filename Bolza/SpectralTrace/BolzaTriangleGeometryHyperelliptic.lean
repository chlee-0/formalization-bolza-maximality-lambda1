/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryFiniteAction
public import Bolza.GlobalQuarter
import Bolza.R2EOctagonBelyiSide.DeckMonodromy
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-!
Identify the fourth power of the actual octagon rotation with the
hyperelliptic involution. The existing marked degree-eight cover gives
uniqueness of its nonidentity deck involution.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic

open Set Topology GluedCurve
open scoped UpperHalfPlane
open Bolza.R2CCyclicCoverIdentification (betaC)
open Bolza.R2EOctagonBelyiSide.Action (XOct pOct r rotation triangleMap triangleGroup)
open Bolza.R2EOctagonBelyiSide.Character (q q_generator q_r_order)
open Bolza.R2EOctagonBelyiSide.CompactGraphExtension (ConnectedTraces.dense)
open Bolza.R2EOctagonBelyiSide.CommonBase (RegularOctagon regularProjection regularProjection_covering)
open Bolza.R2EOctagonBelyiSide.CoverConnectedness (pathConnected_of_transitive_fiber)
open Bolza.R2EOctagonBelyiSide.Deck (DeckGroup q_smul_pOct triangleMap_eq_iff_orbit)
open Bolza.R2EOctagonBelyiSide.DeckMonodromy
open Bolza.R2EOctagonBelyiSide.MarkedFiberExtension (octagon_connectedTraces)
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.OctagonTopology (octagonHausdorff)
open Bolza.R2EOctagonBelyiSide.OrdinaryComparison (all_loop_equiv puncturedPlane_pathConnected)
open Bolza.R2EOctagonBelyiSide.PeripheralComparison (ordinary_base_fiber_nonempty)
open Bolza.R2EOctagonBelyiSide.RegularCover (smul_injective_at)
open Bolza.R2DCurvePeripheralMonodromy.Loops (periph0)
open Bolza.GlobalReciprocal (hyperelliptic)

private theorem regularOctagon_pathConnected (N : Normalization) :
    PathConnectedSpace (RegularOctagon N) := by
  letI basePathConnected := puncturedPlane_pathConnected
  obtain ⟨a⟩ := ordinary_base_fiber_nonempty N
  obtain ⟨e, he⟩ := all_loop_equiv N a
  apply pathConnected_of_transitive_fiber (regularProjection_covering N) a
  intro b
  obtain ⟨n, _, h⟩ := Bolza.R2DCurvePeripheralMonodromy.fiber_transitive (e a) (e b)
  exact ⟨periph0 ^ n, e.injective ((he (periph0 ^ n) a).trans h)⟩

/-- Any continuous self-map over the actual marked degree-eight map is
one of its specified deck transformations. -/
theorem exists_deck_of_beta_preserving (N : Normalization) (F : XOct → XOct)
    (hf : Continuous F) (hF : ∀ x, betaOct N (F x) = betaOct N x) :
    ∃ g : DeckGroup, ∀ x, F x = g • x := by
  letI regularPathConnected := regularOctagon_pathConnected N
  letI octagonT2 : T2Space XOct := octagonHausdorff
  let f : RegularOctagon N → RegularOctagon N := fun x =>
    ⟨F x.val, by rw [Set.mem_preimage, hF x.val]; exact x.property⟩
  have hproj : regularProjection N ∘ f = regularProjection N := by
    funext x
    exact (regularProjection_eq_iff N (f x) x).mpr (N.map.injective (hF x.val))
  obtain ⟨a⟩ := ordinary_base_fiber_nonempty N
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (triangleMap_eq_iff_orbit.mp
    (N.map.injective (hF a.val.val)))
  have hf' : Continuous f := (hf.comp continuous_subtypeVal).subtype_mk _
  have hfg : f = regularDeck N g :=
    (regularProjection_covering N).eq_of_comp_eq hf' (regularDeck_continuous N g)
      (hproj.trans (funext (regularProjection_deck N g)).symm)
      a.val (Subtype.ext hg.symm)
  refine ⟨g, fun x => ?_⟩
  have hclosed : IsClosed {x : XOct | F x = g • x} := isClosed_eq hf (continuous_const_smul g)
  have hd := (octagon_connectedTraces N).dense
  apply hclosed.closure_subset_iff.mpr (fun y hy => ?_) (hd x)
  exact congrArg Subtype.val (congrFun hfg (⟨y, hy⟩ : RegularOctagon N))

private theorem cyclic_involution (g : DeckGroup) (hg : g ^ 2 = 1) (hne : g ≠ 1) :
    g = q r ^ 4 := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (q_generator g)
  have hpow : q r ^ (n * 2 : ℤ) = 1 := by
    rw [zpow_mul, zpow_two, ← pow_two]
    exact hg
  have hd : (8 : ℤ) ∣ n * 2 := by
    simpa only [q_r_order, Nat.cast_ofNat] using (orderOf_dvd_iff_zpow_eq_one.mpr hpow)
  have hn : ¬ (8 : ℤ) ∣ n := by
    intro hd'
    exact hne (orderOf_dvd_iff_zpow_eq_one.mp (by simpa only [q_r_order, Nat.cast_ofNat] using hd'))
  have h4 : (8 : ℤ) ∣ n - 4 := by omega
  rw [← zpow_natCast]
  exact orderOf_dvd_sub_iff_zpow_eq_zpow.mp (by simpa only [q_r_order, Nat.cast_ofNat] using h4)

private theorem hyperelliptic_beta (p : Space) : betaC (hyperelliptic p) = betaC p := by
  unfold betaC
  rw [Function.comp_apply, Function.comp_apply, BranchProjection.branch_even]

private theorem hyperelliptic_ne_id : ∃ p : Space, hyperelliptic p ≠ p := by
  obtain ⟨a, ha⟩ := BranchProjection.affineX_surjective (2 : ℂ)
  refine ⟨inclusion false a, fun he => ?_⟩
  have hy := (HyperellipticQuotient.fixed_in_copy false a).mp he
  have h := Bolza.R2CCyclicCoverIdentification.affine_square a
  change a.val.1 = 2 at ha
  norm_num [ha, hy] at h

private theorem hyperelliptic_deck_element (N : Normalization) (E : XOct ≃ₜ Space)
    (hE : betaC ∘ E = betaOct N) : ∀ x, E (q r ^ 4 • x) = hyperelliptic (E x) := by
  let F : XOct → XOct := E.symm ∘ hyperelliptic ∘ E
  have hf : Continuous F :=
    E.symm.continuous.comp (hyperelliptic.continuous.comp E.continuous)
  have hF (x : XOct) : betaOct N (F x) = betaOct N x := by
    rw [← congrFun hE (F x), ← congrFun hE x]
    change betaC (E (E.symm (hyperelliptic (E x)))) = betaC (E x)
    rw [E.apply_symm_apply, hyperelliptic_beta]
  obtain ⟨g, hg⟩ := exists_deck_of_beta_preserving N F hf hF
  have hact (x : XOct) : E (g • x) = hyperelliptic (E x) := by
    rw [← hg x]
    exact E.apply_symm_apply _
  have hne : g ≠ 1 := by
    obtain ⟨p, hp⟩ := hyperelliptic_ne_id
    obtain ⟨x, rfl⟩ := E.surjective p
    intro h
    exact hp (by simpa only [h, one_smul] using (hact x).symm)
  have hs : g ^ 2 = 1 := by
    obtain ⟨a⟩ := ordinary_base_fiber_nonempty N
    apply smul_injective_at a.val.val (regularDeck_stabilizer N a.val)
    apply E.injective
    dsimp only
    rw [pow_two, mul_smul, hact, hact, HyperellipticQuotient.involution, one_smul]
  exact cyclic_involution g hs hne ▸ hact

/-- The same octagon rotation that generates the triangle group lifts the
actual hyperelliptic involution of the marked curve comparison. -/
theorem fourth_rotation_projects (N : Normalization) (E : XOct ≃ₜ Space)
    (hE : betaC ∘ E = betaOct N) (z : ℍ) :
    E (pOct ((R2EOctagonBelyiSide.Action.rotation ^ 4) z)) = hyperelliptic (E (pOct z)) := by
  have h := hyperelliptic_deck_element N E hE (pOct z)
  rw [← map_pow, q_smul_pOct] at h
  exact h

/-- Match the fourth power of the geometric generator to the fourth power
of the pinned algebraic quarter-turn, on the same projected point. -/
theorem fourth_rotation_eq_quarter_fourth (N : Normalization) (E : XOct ≃ₜ Space)
    (hE : betaC ∘ E = betaOct N) (z : ℍ) :
    E (pOct ((R2EOctagonBelyiSide.Action.rotation ^ 4) z)) = (GlobalQuarter.homeomorph ^ 4) (E (pOct z)) := by
  rw [fourth_rotation_projects N E hE]
  change hyperelliptic (E (pOct z)) = _
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  simp only [pow_two, Homeomorph.mul_apply]
  -- `GlobalQuarter.homeomorph` is exposed with `toFun := quarter`.
  exact (GlobalQuarter.quarter_fourth (E (pOct z))).symm

end Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic

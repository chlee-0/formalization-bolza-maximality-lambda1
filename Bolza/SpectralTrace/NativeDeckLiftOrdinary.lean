/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryInvariantDegree
public import Bolza.R2EOctagonBelyiSide.CurveOrdinaryGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Local injectivity for the actual degree-48 invariant off its three marked values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftOrdinary

open Set Filter Topology GluedCurve
open BranchProjection (branch branch_first affineX branch_continuous)
open R2CCyclicCoverIdentification (betaC betaC_first)
open R2EOctagonBelyiSide.CurveOrdinaryGerm (betaC_left_inverse_germ)
open R2EOctagonBelyiSide.NormalizedMap (branchValues)
open BolzaTriangleGeometryInvariant
open BolzaTriangleGeometryInvariantDegree (sphereInvariant_fiber_iff)
open BolzaTriangleGeometryInvariantRoots (root_not_branch denominator_ne_zero)
open ThinPartVertexDensityFactor (A B E A_analytic)
open ThinPartOctahedralRamification (D face edge face_hasDerivAt edge_eq_one_sub_face)

theorem ordinary_affine (p : Space) (hp : curveInvariant p ∈ branchValuesᶜ) :
    ∃ a : Affine, p = inclusion false a ∧ a.val.1 ≠ 0 ∧ a.val.1 ^ 4 ≠ 1 ∧
      face a.val.1 ≠ 0 ∧ face a.val.1 ≠ 1 := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [curveInvariant_finite] at hp
    have hD : D a.val.1 ≠ 0 := by
      intro h
      apply hp
      rw [sphereInvariant_at_pole h]
      exact Or.inr (Or.inr rfl)
    rw [sphereInvariant_at_finite hD] at hp
    have h0 : face a.val.1 ≠ 0 := fun h => hp (Or.inl (congrArg ((↑) : ℂ → OnePoint ℂ) h))
    have h1 : face a.val.1 ≠ 1 :=
      fun h => hp (Or.inr (Or.inl (congrArg ((↑) : ℂ → OnePoint ℂ) h)))
    have hroot := (sphereInvariant_fiber_iff (face a.val.1) a.val.1).mp (sphereInvariant_at_finite hD)
    obtain ⟨hz, hz4⟩ := root_not_branch hroot
    exact ⟨a, rfl, hz, hz4, h0, h1⟩
  · exact (hp (by rw [curveInvariant_infty]; exact Or.inr (Or.inr rfl))).elim

theorem sphereInvariant_eventually_injOn {z : ℂ} (hz : z ≠ 0) (hz4 : z ^ 4 ≠ 1)
    (h0 : face z ≠ 0) (h1 : face z ≠ 1) :
    ∃ U : Set (OnePoint ℂ), U ∈ 𝓝 (z : OnePoint ℂ) ∧ U.InjOn sphereInvariant := by
  have hD := denominator_ne_zero hz hz4
  have hA : A z ≠ 0 := by
    intro h
    apply h0
    simp [face, h]
  have hB : B z ≠ 0 := by
    intro h
    apply h1
    have he := edge_eq_one_sub_face hD
    simp only [edge, h, zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div] at he
    exact ((sub_eq_zero.mp he.symm).symm)
  have hDanalytic : AnalyticAt ℂ D z := by
    unfold D E
    fun_prop
  have hf : AnalyticAt ℂ face z := ((A_analytic z).pow 3).div hDanalytic hD
  have hd : deriv face z ≠ 0 := by
    rw [(face_hasDerivAt hz hz4).deriv]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hA) hB)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)) (pow_ne_zero _ (sub_ne_zero.mpr hz4)))
  let inv := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hl : ∀ᶠ v in 𝓝 z, inv (face v) = v := hf.hasStrictDerivAt.eventually_left_inverse hd
  let S : Set ℂ := {v | D v ≠ 0 ∧ inv (face v) = v}
  have hs : S ∈ 𝓝 z := (D_continuous.continuousAt.eventually_ne hD).and hl
  refine ⟨((↑) : ℂ → OnePoint ℂ) '' S, ?_, ?_⟩
  · rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq z]
    exact Filter.mem_map.mpr (mem_of_superset hs fun w hw => ⟨w, hw, rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
    have huf : D u ≠ 0 ∧ inv (face u) = u := hu
    have hvf : D v ≠ 0 ∧ inv (face v) = v := hv
    rw [sphereInvariant_at_finite huf.1, sphereInvariant_at_finite hvf.1, OnePoint.coe_eq_coe] at he
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (huf.2.symm.trans ((congrArg inv he).trans hvf.2))

theorem curveInvariant_locally_injective (p : Space) (hp : curveInvariant p ∈ branchValuesᶜ) :
    ∃ U : Set Space, IsOpen U ∧ p ∈ U ∧ U.InjOn curveInvariant := by
  obtain ⟨a, rfl, hz, hz4, h0, h1⟩ := ordinary_affine p hp
  have hb : betaC (inclusion false a) ∈ branchValuesᶜ := by
    rw [betaC_first]
    rintro (he | he | he)
    · exact hz (eq_zero_of_pow_eq_zero (OnePoint.coe_eq_coe.mp he))
    · exact hz4 (OnePoint.coe_eq_coe.mp he)
    · exact OnePoint.coe_ne_infty _ he
  obtain ⟨s, _, hs⟩ := betaC_left_inverse_germ (inclusion false a) hb
  obtain ⟨V, hV, hVi⟩ := sphereInvariant_eventually_injOn hz hz4 h0 h1
  have hbranch : branch (inclusion false a) = (a.val.1 : OnePoint ℂ) := branch_first a
  have hpre : branch ⁻¹' V ∈ 𝓝 (inclusion false a) :=
    branch_continuous.continuousAt.preimage_mem_nhds (hbranch.symm ▸ hV)
  have hnh : (branch ⁻¹' V ∩ {q | s (betaC q) = q}) ∈ 𝓝 (inclusion false a) :=
    inter_mem hpre hs
  obtain ⟨U, hsub, hU, hpU⟩ := mem_nhds_iff.mp hnh
  refine ⟨U, hU, hpU, fun x hx y hy hxy => ?_⟩
  have he : branch x = branch y := hVi (hsub hx).1 (hsub hy).1 hxy
  have hbeta : betaC x = betaC y := congrArg (OnePoint.map fun w : ℂ => w ^ 4) he
  exact (hsub hx).2.symm.trans ((congrArg s hbeta).trans (hsub hy).2)

end Bolza.SpectralTrace.NativeDeckLiftOrdinary

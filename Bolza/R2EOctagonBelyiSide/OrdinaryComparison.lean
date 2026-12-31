/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.PeripheralGeneration
public import Bolza.R2EOctagonBelyiSide.PeripheralComparison
public import Bolza.R2EOctagonBelyiSide.PointedCoverComparison
public import Bolza.R2EOctagonBelyiSide.CoverConnectedness
public import Bolza.R2CCyclicCoverIdentification

/-! From R2d's two checked peripheral actions to the ordinary covering isomorphism. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.OrdinaryComparison

open Set Topology
open Bolza.R2CCyclicCoverIdentification (RestrictedCurve curveToCyclic curveProjection baseInclusion
  curveProjection_spec projection_comp_curveToCyclic betaC)
open Bolza.R2CCyclicCoverIdentification.Base (U Z projection)
open Bolza.R2CCyclicCoverIdentification.Covering (projection_isCoveringMap)
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2EOctagonBelyiSide.CommonBase
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization)
open Bolza.R2EOctagonBelyiSide.PeripheralComparison
open Bolza.R2EOctagonBelyiSide.PeripheralGeneration
open Bolza.R2EOctagonBelyiSide.PeripheralPatches
open Bolza.R2EOctagonBelyiSide.CoverConnectedness
open Bolza.R2EOctagonBelyiSide.PointedCoverComparison

abbrev CurveFiber := R2DCurvePeripheralMonodromy.Fiber.Fiber

theorem all_loop_equiv (N : Normalization) (a : Fiber N) :
    ∃ e : Fiber N ≃ CurveFiber, ∀ (γ : FundamentalGroup U basePt) (x : Fiber N),
      e (monodromy N γ x) = R2DCurvePeripheralMonodromy.monodromy γ (e x) := by
  obtain ⟨e, h0, h1⟩ := peripheral_equiv N a
  let f := e.permCongrHom.toMonoidHom.comp (monodromy N)
  have hf (γ : FundamentalGroup U basePt) (x : Fiber N) :
      f γ (e x) = e (monodromy N γ x) := by
    change e (monodromy N γ (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have he (γ : FundamentalGroup U basePt)
      (hγ : ∀ x : Fiber N, e (monodromy N γ x) =
        R2DCurvePeripheralMonodromy.monodromy γ (e x)) :
      f γ = R2DCurvePeripheralMonodromy.monodromy γ := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (hf γ x).trans (hγ x)
  have hh := fundamentalGroup_hom_ext f R2DCurvePeripheralMonodromy.monodromy
    (he periph0 h0) (he periph1 h1)
  refine ⟨e, fun γ x => (hf γ x).symm.trans ?_⟩
  exact congrArg (fun ϱ : FundamentalGroup U basePt →* Equiv.Perm CurveFiber => ϱ γ (e x)) hh

theorem puncturedPlane_pathConnected : PathConnectedSpace U := by
  apply pathConnectedSpace_iff_univ.mpr
  rw [← patches_cover]
  exact leftPatch_pathConnected.union rightPatch_pathConnected ⟨basePt, base_left, base_right⟩

theorem exists_cyclic_cover_homeomorph (N : Normalization) :
    ∃ F : RegularOctagon N ≃ₜ Z, projection ∘ F = regularProjection N := by
  letI basePathConnected := puncturedPlane_pathConnected
  letI baseLocallyPathConnected := puncturedPlane_open.locallyPathConnectedSpace
  let cp := regularProjection_covering N
  let cq := projection_isCoveringMap
  letI octagonLocallyPathConnected := locallyPathConnected_of_localHomeomorph cp.isLocalHomeomorph
  letI curveLocallyPathConnected := locallyPathConnected_of_localHomeomorph cq.isLocalHomeomorph
  obtain ⟨a⟩ := ordinary_base_fiber_nonempty N
  obtain ⟨e, he⟩ := all_loop_equiv N a
  have hcurve (b : CurveFiber) :
      ∃ γ : FundamentalGroup U basePt, R2DCurvePeripheralMonodromy.monodromy γ (e a) = b := by
    obtain ⟨n, _, h⟩ := R2DCurvePeripheralMonodromy.fiber_transitive (e a) b
    exact ⟨periph0 ^ n, h⟩
  letI curvePathConnected := pathConnected_of_transitive_fiber cq (e a) hcurve
  have hoct (b : Fiber N) : ∃ γ : FundamentalGroup U basePt, monodromy N γ a = b := by
    obtain ⟨γ, h⟩ := hcurve (e b)
    exact ⟨γ, e.injective ((he γ a).trans h)⟩
  letI octagonPathConnected := pathConnected_of_transitive_fiber cp a hoct
  obtain ⟨F, _, hF⟩ := exists_cover_homeomorph cp cq a e he
  exact ⟨F, hF⟩

theorem regularProjection_beta (N : Normalization) (x : RegularOctagon N) :
    baseInclusion (regularProjection N x) = NormalizedMap.betaOct N x.val := by
  let y := (NormalizedMap.branchValuesᶜ).restrictPreimage (NormalizedMap.betaOct N) x
  exact congrArg Subtype.val (regularBaseHomeomorph.apply_symm_apply y)

/-- The actual punctured quotients are homeomorphic over the common marked sphere. -/
theorem exists_ordinary_comparison (N : Normalization) :
    ∃ F : RegularOctagon N ≃ₜ RestrictedCurve,
      ∀ x : RegularOctagon N, betaC (F x).val = NormalizedMap.betaOct N x.val := by
  obtain ⟨E, hE⟩ := exists_cyclic_cover_homeomorph N
  let F := E.trans curveToCyclic.symm
  refine ⟨F, fun x => ?_⟩
  have he : curveToCyclic (F x) = E x := curveToCyclic.apply_symm_apply (E x)
  have hp : curveProjection (F x) = regularProjection N x :=
    (congrFun projection_comp_curveToCyclic (F x)).symm.trans
      ((congrArg projection he).trans (congrFun hE x))
  exact (curveProjection_spec (F x)).symm.trans
    ((congrArg baseInclusion hp).trans (regularProjection_beta N x))

end Bolza.R2EOctagonBelyiSide.OrdinaryComparison

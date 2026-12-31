/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homotopy.Lifting

/-! Path connectedness and local path connectedness for the unbranched comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CoverConnectedness

open Filter Set Topology

universe u v

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

theorem locallyPathConnected_of_localHomeomorph [LocallyPathConnectedSpace B]
    {p : A → B} (hp : IsLocalHomeomorph p) : LocallyPathConnectedSpace A where
  path_connected_basis a := by
    rw [hasBasis_self]
    intro s hs
    obtain ⟨e, ha, _⟩ := hp a
    letI connectedTarget : LocallyPathConnectedSpace e.target :=
      e.open_target.locallyPathConnectedSpace
    letI connectedSource : LocallyPathConnectedSpace e.source :=
      e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
    let a' : e.source := ⟨a, ha⟩
    have hs' : Subtype.val ⁻¹' s ∈ 𝓝 a' :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hs
    obtain ⟨v, hv, hsub⟩ := (path_connected_basis a').mem_iff.mp hs'
    refine ⟨Subtype.val '' v, ?_, hv.2.image continuous_subtypeVal, ?_⟩
    · exact e.open_source.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hv.1
    · rintro _ ⟨z, hz, rfl⟩
      exact hsub hz

private theorem joins_monodromy {p : A → B} (cov : IsCoveringMap p) {x : B} (a : p ⁻¹' {x})
    (γ : Path.Homotopic.Quotient x x) :
    Joined a.val (cov.monodromy γ a).val := by
  obtain ⟨γ⟩ := γ
  let h := γ.source.trans a.property.symm
  let Γ := cov.liftPath γ.toContinuousMap a.val h
  have hzero : Γ 0 = a.val := cov.liftPath_zero γ.toContinuousMap a.val h
  have hend := cov.monodromy_eq_apply_one (γ := γ) (e := a) (Γ := Γ)
    (cov.liftPath_lifts γ.toContinuousMap a.val h) hzero
  exact ⟨⟨Γ, hzero, hend.symm⟩⟩

/-- One transitive fiber over a path connected base joins the total space. -/
theorem pathConnected_of_transitive_fiber {p : A → B} (cov : IsCoveringMap p)
    [PathConnectedSpace B] {x : B} (a : p ⁻¹' {x})
    (h : ∀ b : p ⁻¹' {x}, ∃ γ : FundamentalGroup B x, cov.monodromyPerm x γ a = b) :
    PathConnectedSpace A := by
  apply pathConnectedSpace_iff_eq.mpr
  refine ⟨a.val, Set.eq_univ_of_forall fun y => ?_⟩
  let γ := PathConnectedSpace.somePath (p y) x
  let Γ := cov.liftPath γ.toContinuousMap y γ.source
  have hp : p (Γ 1) = x :=
    (congrFun (cov.liftPath_lifts γ.toContinuousMap y γ.source) 1).trans γ.target
  let b : p ⁻¹' {x} := ⟨Γ 1, hp⟩
  obtain ⟨g, hg⟩ := h b
  have hj : Joined a.val b.val := by
    rw [← hg]
    exact joins_monodromy cov a g.asHom
  have hy : Joined y b.val := ⟨⟨Γ, cov.liftPath_zero γ.toContinuousMap y γ.source, rfl⟩⟩
  exact hj.trans hy.symm

end Bolza.R2EOctagonBelyiSide.CoverConnectedness

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Deck
public import Bolza.R2EOctagonBelyiSide.OctagonComplex

/-! The descended deck transformations are holomorphic in the actual quotient atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.DeckComplex

open Filter Topology
open scoped UpperHalfPlane Manifold ContDiff
open Bolza.R2AOctagonGenerators.MatrixBase (R H)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.OctagonComplex
open Bolza.R2EOctagonBelyiSide.OctagonTopology (localDisjoint)
open ThinPartAmbientCharts (branch branch_source branch_section)
open ThinPartUniformizingAction (nativeSL2)

local notation "IC" => 𝓘(ℂ)

theorem triangle_motion_analytic (g : triangleGroup) : ContMDiff IC IC ω (g : ℍ ≃ᵢ ℍ) := by
  have hle : triangleGroup ≤ nativeSL2.range := by
    rw [triangleGroup, Subgroup.closure_le]
    intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact ⟨R, rfl⟩
    · exact ⟨H, rfl⟩
  obtain ⟨m, hm⟩ := hle g.property
  rw [← hm]
  exact matrix_action_analytic m

theorem deck_smul_analytic (g : DeckGroup) :
    ContMDiff IC IC ω ((g • ·) : XOct → XOct) := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective cyclicSides g
  intro x
  let z := x.out
  let v := branch octagonGroup localDisjoint z
  have hx : x ∈ v.source := by
    have hq : pOct z = x := Quotient.out_eq x
    exact hq ▸ branch_source octagonGroup localDisjoint z
  have hb : ContMDiffAt IC IC ω v x :=
    (inverseBranch_analytic z).contMDiffAt (v.open_source.mem_nhds hx)
  have hm := (triangle_motion_analytic k (v x)).comp x hb
  have hp := (pOct_analytic ((k : ℍ ≃ᵢ ℍ) (v x))).comp x hm
  apply hp.congr_of_eventuallyEq
  filter_upwards [v.open_source.mem_nhds hx] with y hy
  calc
    q k • y = q k • pOct (v y) :=
      congrArg (fun w : XOct => q k • w) (branch_section octagonGroup localDisjoint z y hy).symm
    _ = pOct ((k : ℍ ≃ᵢ ℍ) (v y)) := q_smul_pOct k (v y)

end Bolza.R2EOctagonBelyiSide.DeckComplex

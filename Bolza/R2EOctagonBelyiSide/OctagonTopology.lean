/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Action
public import Bolza.ThinPartAmbientLocalTests

/-! The free quotient and its topology follow from the arithmetic displacement bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.OctagonTopology

open Topology Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open ThinPartEmbeddedCollar ThinPartAmbientCharts
open WPNativeBolzaEvaluation (systole systole_pos)

theorem localDisjoint : LocalDisjoint octagonGroup := by
  intro z
  refine ⟨ball z (systole / 2), Metric.ball_mem_nhds z (half_pos systole_pos), ?_⟩
  rintro g ⟨w, ⟨v, hv, rfl⟩, hw⟩
  by_contra hg
  have hd := BolzaQuaternionOrder.bolza_displacement g hg z
  have ht := dist_triangle z ((g : ℍ ≃ᵢ ℍ) v) ((g : ℍ ≃ᵢ ℍ) z)
  rw [(g : ℍ ≃ᵢ ℍ).dist_eq] at ht
  have hv' : dist v z < systole / 2 := hv
  have hw' : dist z ((g : ℍ ≃ᵢ ℍ) v) < systole / 2 := by
    rw [dist_comm]
    exact hw
  linarith

theorem octagon_free (g : octagonGroup) (z : ℍ) (hz : (g : ℍ ≃ᵢ ℍ) z = z) : g = 1 :=
  localDisjoint_free octagonGroup localDisjoint g z hz

theorem pOct_covering : IsCoveringMap pOct :=
  projection_covering octagonGroup localDisjoint

instance octagonHausdorff : T2Space XOct :=
  ThinPartAmbientLocalTests.ambient_t2 octagonGroup localDisjoint

instance octagonConnected : ConnectedSpace XOct := by
  have hs : Function.Surjective
      (pOct ∘ ThinPartFermi.lift 1) := by
    intro q
    refine ⟨ThinPartFermi.inverse 1 q.out, ?_⟩
    rw [Function.comp_apply, ThinPartFermi.inverse_right 1 one_ne_zero]
    exact Quotient.out_eq q
  exact hs.connectedSpace
    ((ambientProjection_continuous octagonGroup).comp (ThinPartFermi.lift_continuous 1))

end Bolza.R2EOctagonBelyiSide.OctagonTopology

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinPatchAtlas

/-! Extend a test supported inside a marked chart rectangle by zero in the plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinWallReadout

open Filter GluedCurve Set
open scoped ContDiff Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinPatch (chart inverse_germ)
open NativeKleinPatchAtlas (chart_maximal)
open NativeKleinMetric (point)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ)

local notation "C" => chart G I z

/-- Extend the coordinate test by zero when its support lies in a chart
subset contained in a closed part of the chart target. -/
theorem test_readout_of_closed (t : Space → ℝ) (ht : ContMDiff P IR 1 t)
    {S K : Set Plane} (hK : IsClosed K) (hSK : S ⊆ K) (hKC : K ⊆ (C).target)
    (hs : tsupport t ⊆ (C).symm '' S) :
    ∃ η : Plane → ℝ, ContDiff ℝ 1 η ∧
      (∀ p ∉ S, η p = 0) ∧
      ∀ p ∈ (C).target, (t ∘ point G I) =ᶠ[𝓝 p] η := by
  classical
  let η := (C).target.indicator (t ∘ (C).symm)
  have hzero (p : Plane) (hp : p ∉ S) : η p = 0 := by
    by_cases hC : p ∈ (C).target
    · change (C).target.indicator (t ∘ (C).symm) p = 0
      rw [indicator_of_mem hC]
      change t ((C).symm p) = 0
      by_contra hne
      have ht' : (C).symm p ∈ tsupport t :=
        (subset_tsupport t) (show (C).symm p ∈ Function.support t from hne)
      obtain ⟨q,hq,he⟩ := hs ht'
      have hqC : q ∈ (C).target := hKC (hSK hq)
      exact hp ((C).symm.injOn hqC hC he ▸ hq)
    · exact indicator_of_notMem hC _
  have he (p : Plane) (hp : p ∈ (C).target) :
      η =ᶠ[𝓝 p] t ∘ (C).symm := by
    filter_upwards [(C).open_target.mem_nhds hp] with q hq
    exact indicator_of_mem hq _
  refine ⟨η, contDiff_iff_contDiffAt.mpr ?_, hzero, ?_⟩
  · intro p
    by_cases hp : p ∈ K
    · have hpC := hKC hp
      have hC := chart_maximal G I z
      rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hC
      have hinv : ContMDiffAt P P 1 (C).symm p :=
        (hC.2.contMDiffAt ((C).open_target.mem_nhds hpC)).of_le (by simp)
      have ht' := ht.contMDiffAt.comp p hinv
      exact (contMDiffAt_iff_contDiffAt.mp ht').congr_of_eventuallyEq (he p hpC)
    · have hn : ∀ᶠ q in 𝓝 p, q ∉ K :=
        hK.isOpen_compl.mem_nhds hp
      have hv : η =ᶠ[𝓝 p] (fun _ : Plane => (0 : ℝ)) :=
        hn.mono fun q hq => hzero q (fun hq' => hq (hSK hq'))
      exact contDiffAt_const.congr_of_eventuallyEq hv
  · intro p hp
    have h := inverse_germ G I z hp
    have hcomp : t ∘ (C).symm =ᶠ[𝓝 p] t ∘ point G I :=
      h.mono fun q hq => congrArg t hq
    exact hcomp.symm.trans (he p hp).symm

/-- The vertical rectangle is the coordinate extension used for the
original native wall test. -/
theorem test_readout (t : Space → ℝ) (ht : ContMDiff P IR 1 t)
    {a b c h : ℝ} (hRect : Icc ((a,c) : Plane) (b,h) ⊆ (C).target)
    (hs : tsupport t ⊆ (C).symm '' (Ioo a b ×ˢ Ioo c h)) :
    ∃ η : Plane → ℝ, ContDiff ℝ 1 η ∧
      (∀ p ∉ (Ioo a b ×ˢ Ioo c h), η p = 0) ∧
      ∀ p ∈ (C).target, (t ∘ point G I) =ᶠ[𝓝 p] η := by
  apply test_readout_of_closed G I z t ht isClosed_Icc _ hRect hs
  intro p hp
  exact ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩

end Bolza.KYBall.NativeKleinWallReadout

#print axioms Bolza.KYBall.NativeKleinWallReadout.test_readout

#print axioms Bolza.KYBall.NativeKleinWallReadout.test_readout_of_closed

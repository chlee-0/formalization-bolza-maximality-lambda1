/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeWeakVertexRemoval
import Bolza.KYBall.NativeSmoothTestPatching
import Batteries.Tactic.OpenPrivate

/-! Assemble native weak identities across isolated exceptional lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeWeakIsolatedLifts

open GluedCurve MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)

open private projection_open from Bolza.KYBall.DiskEmbedding

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "D" => Reference.energy G A

/-- The native weak equation for all smooth tests supported in the given open set. -/
def WeakOn (u : H) (L : Lp ℝ 2 μ) (U : Set Space) : Prop :=
  ∀ (v : H) (t : Space → ℝ), ContMDiff P IR ∞ t →
    tsupport t ⊆ U → t =ᵐ[μ] (val v : Space → ℝ) → D u v = inner ℝ L (val v)

/-- The weak equation on the good lifts suffices if every lift has a small
punctured disk of good lifts. The sets of good lifts need no quotient
invariance: local tests use the chosen lift, and the native disks cover
the surface by surjectivity. -/
theorem weak_of_isolated_lifts
    (u : H) (L : Lp ℝ 2 μ) (f : Space → ℝ) (hf : ContMDiff P IR 1 f)
    (hu : (val u : Space → ℝ) =ᵐ[μ] f) (bad : Set ℍ)
    (hisolated : ∀ z : ℍ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ball z r \ {z} ⊆ badᶜ)
    (hgood : ∀ z : ℍ, z ∉ bad →
      ∃ U : Set Space, IsOpen U ∧ G.projection z ∈ U ∧ WeakOn G A u L U) :
    ∀ v : H, D u v = inner ℝ L (val v) := by
  classical
  let X := {z : ℍ // z ∉ bad}
  let W (z : X) := (hgood z.val z.property).choose
  have hW (z : X) : IsOpen (W z) ∧ G.projection z.val ∈ W z ∧ WeakOn G A u L (W z) :=
    (hgood z.val z.property).choose_spec
  choose r hr hr₁ hball using hisolated
  let U (z : ℍ) := G.projection '' ball z (r z)
  have hopen (z : ℍ) : IsOpen (U z) :=
    projection_open G _ isOpen_ball
  have hcover : (univ : Set Space) ⊆ ⋃ z : ℍ, U z := by
    intro x _
    obtain ⟨z, rfl⟩ := T3NativeWPCover.surjective G x
    exact mem_iUnion.mpr ⟨z, ⟨z, mem_ball_self (hr z), rfl⟩⟩
  apply NativeSmoothTestPatching.weak_of_open_cover G A U hopen hcover u L
  intro z v t ht hs hv
  apply NativeWeakVertexRemoval.weak_of_punctured G A z (hr z) (hr₁ z) u L f hf hu _ v t ht hs hv
  intro w g hg hgs hgw
  apply NativeSmoothTestPatching.weak_of_cover_tsupport G A W (fun q => (hW q).1)
    u L (fun q => (hW q).2.2) w g hg _ hgw
  intro y hy
  obtain ⟨q, hq, rfl⟩ := hgs hy
  let q' : X := ⟨q, hball z hq⟩
  exact mem_iUnion.mpr ⟨q', (hW q').2.1⟩

end Bolza.KYBall.NativeWeakIsolatedLifts

#print axioms Bolza.KYBall.NativeWeakIsolatedLifts.weak_of_isolated_lifts

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BolzaQuaternionOrder
public import Bolza.Q1CQuotientAtlasComparison.LocalInverse
public import Bolza.R2CCyclicCoverIdentification
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.R2FMetricTransport.Base

open Set Topology Metric
open Q1CQuotientAtlasComparison.LocalInverse
open scoped ContDiff Manifold UpperHalfPlane
open GluedCurve CurveAtlas ThinPartAmbientCharts ThinPartEmbeddedCollar

local notation "C" => 𝓘(ℂ, ℂ)
local notation "R" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

/-- The effective native deck group, including the quotient by the matrix action kernel. -/
abbrev group : Subgroup (ℍ ≃ᵢ ℍ) :=
  ThinPartUniformizingAction.nativeGroup BolzaQuaternionOrder.lambdaB

/-- A ball of one third of the displacement lower bound is disjoint from
each of its nonidentity translates. -/
theorem disjoint : LocalDisjoint group := by
  let r := WPNativeBolzaEvaluation.systole / 3
  have hs := WPNativeBolzaEvaluation.systole_pos
  intro z
  refine ⟨ball z r, ball_mem_nhds z (by dsimp [r]; linarith), ?_⟩
  intro g hg
  by_contra hne
  obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hg
  have h₁ : dist z ((g : ℍ ≃ᵢ ℍ) u) < r :=
    (dist_comm z ((g : ℍ ≃ᵢ ℍ) u)).trans_lt hx
  have h₂ : dist ((g : ℍ ≃ᵢ ℍ) u) ((g : ℍ ≃ᵢ ℍ) z) < r :=
    ((g : ℍ ≃ᵢ ℍ).dist_eq u z).trans_lt hu
  have h₃ := BolzaQuaternionOrder.bolza_displacement g hne z
  have ht := dist_triangle z ((g : ℍ ≃ᵢ ℍ) u) ((g : ℍ ≃ᵢ ℍ) z)
  dsimp [r] at h₁ h₂
  linarith

theorem analytic : AnalyticAction group :=
  ThinPartUniformizingAction.nativeGroup_analytic BolzaQuaternionOrder.lambdaB

abbrev Orbit := Ambient group

/-- A complex presentation of the actual orbit quotient. The quotient map
in this presentation is the canonical orbit projection followed by the
specified homeomorphism. Its complex local inverse branches are part of
the quotient atlas supplied by R2e. -/
structure OctagonQuotient (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  orbitHomeomorph : Orbit ≃ₜ X
  localDiffeo : IsLocalDiffeomorph C C ω
    (orbitHomeomorph ∘ ambientProjection group)
  beta : X → OnePoint ℂ

/-- The comparison over the marked Belyi sphere, with holomorphicity in
the supplied quotient charts and the existing `CurveAtlas` charts. -/
structure BiholomorphicComparison {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Q : OctagonQuotient X) where
  homeomorph : X ≃ₜ Space
  holomorphic : ContMDiff C C ω (homeomorph : X → Space)
  inverseHolomorphic : ContMDiff C C ω (homeomorph.symm : Space → X)
  beta_comp : R2CCyclicCoverIdentification.betaC ∘ homeomorph = Q.beta

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Q : OctagonQuotient X}

/-- The map of topological quotients underlying the transport. -/
def quotient (F : BiholomorphicComparison Q) : Orbit ≃ₜ Space :=
  Q.orbitHomeomorph.trans F.homeomorph

theorem octagon_compact (F : BiholomorphicComparison Q) : CompactSpace X := by
  letI := CurveTopology.compact_space
  exact F.homeomorph.symm.compactSpace

def projection (F : BiholomorphicComparison Q) : ℍ → Space :=
  quotient F ∘ ambientProjection group

theorem projection_complex (F : BiholomorphicComparison Q) :
    IsLocalDiffeomorph C C ω (projection F) := by
  let e : Diffeomorph C C X Space ω :=
    { toEquiv := F.homeomorph.toEquiv
      contMDiff_toFun := F.holomorphic
      contMDiff_invFun := F.inverseHolomorphic }
  intro z
  exact IsLocalDiffeomorphAt.comp C Space (Q.localDiffeo z)
    (e.isLocalDiffeomorph _)

theorem projection_surjective (F : BiholomorphicComparison Q) :
    Function.Surjective (projection F) :=
  (quotient F).surjective.comp Quotient.mk_surjective

private theorem real_contMDiffOn {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    {f : M → N} {s : Set M} (h : ContMDiffOn C C ω f s) :
    ContMDiffOn R R ω f s := by
  intro x hx
  have hc := contMDiffWithinAt_iff.mp (h x hx)
  exact contMDiffWithinAt_iff.mpr ⟨hc.1, hc.2.restrict_scalars ℝ⟩

theorem projection_real (F : BiholomorphicComparison Q) :
    IsLocalDiffeomorph R R ω (projection F) := by
  intro z
  let h := projection_complex F z
  let b := h.localInverse
  let eR : PartialDiffeomorph R R ℍ Space ω :=
    { toPartialEquiv :=
        { b.toPartialEquiv.symm with
          toFun := projection F
          map_source' := by
            intro u hu
            change projection F u ∈ b.source
            have hv := b.toPartialEquiv.map_target hu
            have he : projection F u = b.toPartialEquiv.symm u :=
              (congrArg (projection F) (b.toPartialEquiv.right_inv hu).symm).trans
                (h.localInverse_right_inv hv)
            rw [he]
            exact hv
          left_inv' := fun _ hu => h.localInverse_left_inv hu
          right_inv' := fun _ hp => h.localInverse_right_inv hp }
      open_source := b.open_target
      open_target := b.open_source
      contMDiffOn_toFun := real_contMDiffOn (projection_complex F).contMDiff.contMDiffOn
      contMDiffOn_invFun := real_contMDiffOn h.contMDiffOn_localInverse }
  exact eR.isLocalDiffeomorphAt R R ω h.localInverse_mem_target

theorem projection_real_model (F : BiholomorphicComparison Q) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph R P ω (projection F) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  intro z
  exact IsLocalDiffeomorphAt.comp P Space (projection_real F z)
    ((ThinPartRealModel.modelEquiv (M := Space)).symm.isLocalDiffeomorph _)

theorem orbitProjection_real :
    letI := ThinPartAmbientCharts.chartedSpace group disjoint
    IsLocalDiffeomorph R P ω (ambientProjection group) := by
  letI := ThinPartAmbientCharts.chartedSpace group disjoint
  intro z
  let b := branch group disjoint z
  let e : PartialDiffeomorph R P ℍ Orbit ω :=
    { toPartialEquiv := b.symm.toPartialEquiv.copy (ambientProjection group)
        (branch_symm group disjoint z) b rfl b.target rfl b.source rfl
      open_source := b.open_target
      open_target := b.open_source
      contMDiffOn_toFun := (projection_analytic group disjoint analytic).contMDiffOn
      contMDiffOn_invFun := fun q hq =>
        (branch_analytic group disjoint analytic z q hq).contMDiffWithinAt }
  apply e.isLocalDiffeomorphAt R P ω
  change z ∈ b.target
  exact (congrArg (fun u => u ∈ b.target) (branch_center group disjoint z)).mp
    (b.map_source (branch_source group disjoint z))

/-- The real analytic comparison used to transport the established orbit
metric. Analyticity of each direction follows by local projection sections. -/
def realComparison (F : BiholomorphicComparison Q) :
    letI := ThinPartAmbientCharts.chartedSpace group disjoint
    Diffeomorph P R Orbit Space ω := by
  letI := ThinPartAmbientCharts.chartedSpace group disjoint
  let e := quotient F
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := contMDiff_of_projection orbitProjection_real Quotient.mk_surjective
        (projection_real F).contMDiff (fun _ => rfl)
      contMDiff_invFun := contMDiff_of_projection (projection_real F) (projection_surjective F)
        orbitProjection_real.contMDiff (fun z => e.symm_apply_apply (ambientProjection group z)) }

end Bolza.R2FMetricTransport.Base

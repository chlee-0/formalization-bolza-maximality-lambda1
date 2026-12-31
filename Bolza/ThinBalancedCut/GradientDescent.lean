/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientSmoothScalar
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.ThinBalancedCut.GradientDescent

open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ContDiff Manifold Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartAmbientDivergence
open ThinPartAmbientSmoothScalar (planarGradient planarGradient_pair smoothGradient)

local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

private theorem lift_deck (f : Ambient Γ → ℝ) (g : Γ) :
    (f ∘ projection Γ) ∘ deck Γ g = f ∘ projection Γ :=
  funext fun p => congrArg f (projection_deck Γ g p)

/-- Fréchet derivatives of the lifted scalar obey the actual deck transition.
At a point of nondifferentiability both derivatives have their library zero value. -/
theorem derivative_deck (ha : AnalyticAction Γ) (f : Ambient Γ → ℝ) (g : Γ) (p v : Plane) :
    fderiv ℝ (f ∘ projection Γ) (deck Γ g p) (fderiv ℝ (deck Γ g) p v) =
      fderiv ℝ (f ∘ projection Γ) p v := by
  let F := f ∘ projection Γ
  change fderiv ℝ F (deck Γ g p) (fderiv ℝ (deck Γ g) p v) = fderiv ℝ F p v
  have hT : Differentiable ℝ (deck Γ g) := (deck_analytic Γ ha g).differentiable (by simp)
  by_cases hd : DifferentiableAt ℝ F (deck Γ g p)
  · have hchain := fderiv_comp p hd (hT p)
    change fderiv ℝ (F ∘ deck Γ g) p = _ at hchain
    rw [show F ∘ deck Γ g = F from lift_deck Γ f g] at hchain
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v) hchain).symm
  · have hn : ¬ DifferentiableAt ℝ F p := by
      intro hp
      have hback : deck Γ g⁻¹ (deck Γ g p) = p := by
        rw [← deck_inverse]
        exact (deck Γ g).symm_apply_apply p
      have hs : DifferentiableAt ℝ F (deck Γ g⁻¹ (deck Γ g p)) := by
        rwa [hback]
      have hInv := ((deck_analytic Γ ha g⁻¹).differentiable (by simp)) (deck Γ g p)
      have hcomp := hs.comp (deck Γ g p) hInv
      change DifferentiableAt ℝ (F ∘ deck Γ g⁻¹) (deck Γ g p) at hcomp
      rw [show F ∘ deck Γ g⁻¹ = F from lift_deck Γ f g⁻¹] at hcomp
      exact hd hcomp
    simp only [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hn,
      IsZeroApply.zero_apply]

private theorem lift_gradient_fibers (ha : AnalyticAction Γ) (f : Ambient Γ → ℝ) (p u : Plane)
    (he : projection Γ p = projection Γ u) :
    letI := chartedSpace Γ h
    mfderiv P P (projection Γ) p (planarGradient (f ∘ projection Γ) p) =
      mfderiv P P (projection Γ) u (planarGradient (f ∘ projection Γ) u) := by
  letI := chartedSpace Γ h
  let A : Plane := mfderiv P P (projection Γ) p (planarGradient (f ∘ projection Γ) p)
  let B : Plane := mfderiv P P (projection Γ) u (planarGradient (f ∘ projection Γ) u)
  let q := projection Γ p
  obtain ⟨g, rfl⟩ := (projection_eq_iff Γ p u).mp he
  have hpair (v : Plane) : ThinPartAmbientMetric.metricMap Γ h ha q A v =
      ThinPartAmbientMetric.metricMap Γ h ha q B v := by
    obtain ⟨w, rfl⟩ := (projection_tangent_bijective Γ h ha p).2 v
    change ThinPartAmbientMetric.metricMap Γ h ha (projection Γ p)
      (mfderiv P P (projection Γ) p _) (mfderiv P P (projection Γ) p w) =
      ThinPartAmbientMetric.metricMap Γ h ha (projection Γ p)
        (mfderiv P P (projection Γ) (deck Γ g p) _) (mfderiv P P (projection Γ) p w)
    rw [projection_metric Γ h ha, planarGradient_pair,
      ← projection_deck_tangent Γ h ha g p w, ← projection_deck Γ g p,
      projection_metric Γ h ha, planarGradient_pair, derivative_deck Γ ha]
  have hz : ThinPartAmbientMetric.metricMap Γ h ha q (A - B) (A - B) = 0 := by
    have hs := congrArg (fun L : Plane →L[ℝ] ℝ => L (A - B))
      ((ThinPartAmbientMetric.metricMap Γ h ha q).map_sub A B)
    simp only [IsSubApply.sub_apply] at hs
    exact hs.trans (sub_eq_zero.mpr (hpair (A - B)))
  change A = B
  by_contra hn
  exact (ne_of_gt (ThinPartAmbientMetric.metric_positive Γ h ha q (A - B)
    (sub_ne_zero.mpr hn))) hz

/-- The existing coordinate formula for a gradient is independent of the lift
also for nonsmooth scalars. -/
theorem gradient_projection (ha : AnalyticAction Γ) (f : Ambient Γ → ℝ) (p : Plane) :
    letI := chartedSpace Γ h
    smoothGradient Γ h f (projection Γ p) =
      mfderiv P P (projection Γ) p (planarGradient (f ∘ projection Γ) p) := by
  letI := chartedSpace Γ h
  let q := projection Γ p
  let u := inverse 1 q.out
  have hu : projection Γ u = q := by
    change ambientProjection Γ (lift 1 (inverse 1 q.out)) = q
    rw [inverse_right 1 one_ne_zero]
    exact Quotient.out_eq _
  exact lift_gradient_fibers Γ h ha f u p hu

private theorem planarGradient_measurable (f : Plane → ℝ) : Measurable (planarGradient f) := by
  unfold planarGradient
  exact (measurable_fderiv_apply_const ℝ f (1, 0)).prodMk
    ((measurable_fderiv_apply_const ℝ f (0, 1)).div
      ((Real.continuous_cosh.comp continuous_fst).measurable.pow_const 2))

private theorem lift_gradient_section_measurable (ha : AnalyticAction Γ) (f : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable Plane (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun p => (⟨projection Γ p, mfderiv P P (projection Γ) p
        (planarGradient (f ∘ projection Γ) p)⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P Plane) := borel _
  letI : BorelSpace (TangentBundle P Plane) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  have hpair : Measurable (fun p => (p, planarGradient (f ∘ projection Γ) p)) :=
    measurable_id.prodMk (planarGradient_measurable _)
  have hmk : Continuous (fun z : Plane × Plane => (⟨z.1, z.2⟩ : TangentBundle P Plane)) :=
    (tangentBundleModelSpaceHomeomorph P).symm.continuous
  have hsection : Measurable (fun p =>
      (⟨p, planarGradient (f ∘ projection Γ) p⟩ : TangentBundle P Plane)) :=
    hmk.measurable.comp hpair
  exact ((ThinPartAmbientDivergence.projection_analytic Γ h ha).continuous_tangentMap (by simp)).measurable.comp hsection

/-- The descended tangent section is Borel for the native atlas. -/
theorem gradient_measurable (ha : AnalyticAction Γ) (f : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q, smoothGradient Γ h f q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  let cover := ThinPartAmbientL2.canonicalCover Γ h
  let H (n : ℕ) (q : cover.cell n) : TangentBundle P (Ambient Γ) :=
    let p := localChart Γ h (cover.point n).out q.val
    ⟨projection Γ p, mfderiv P P (projection Γ) p (planarGradient (f ∘ projection Γ) p)⟩
  have hH (n : ℕ) : Measurable (H n) := by
    have hc : Continuous (fun q : cover.cell n => localChart Γ h (cover.point n).out q.val) :=
      (localChart Γ h (cover.point n).out).continuousOn.comp_continuous continuous_subtypeVal
        (fun q => cover.cell_subset n q.property)
    exact (lift_gradient_section_measurable Γ h ha f).comp hc.measurable
  convert cover.glue_measurable H hH using 1
  funext q
  obtain ⟨n, hn⟩ := cover.mem_cell q
  rw [cover.glue_of_mem H hn]
  let e := localChart Γ h (cover.point n).out
  have he : projection Γ (e q) = q :=
    (localChart_symm Γ h (cover.point n).out (e q)).symm.trans
      (e.left_inv (cover.cell_subset n hn))
  have hgrad := gradient_projection Γ h ha f (e q)
  change (⟨q, smoothGradient Γ h f q⟩ : TangentBundle P (Ambient Γ)) =
    ⟨projection Γ (e q), mfderiv P P (projection Γ) (e q)
      (planarGradient (f ∘ projection Γ) (e q))⟩
  rw [← hgrad]
  exact (congrArg (fun x : Ambient Γ =>
    (⟨x, smoothGradient Γ h f x⟩ : TangentBundle P (Ambient Γ))) he).symm

end Bolza.ThinBalancedCut.GradientDescent

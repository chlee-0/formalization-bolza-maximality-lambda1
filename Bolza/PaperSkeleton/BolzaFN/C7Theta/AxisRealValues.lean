/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.TriangleDiskCoordinate
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.CircleCrossRatio
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Octagon
import Bolza.SpectralTrace.NativeDeckLiftSphereAffine
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisRealValues

open Set Topology
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (pTriangle triangleGroup pOct triangleMap_pOct triangleMap_continuous octagonGroup)
open R2EOctagonBelyiSide.NormalizedMap (Normalization betaOct)
open R2EOctagonBelyiSide.MarkedValues (center_ne_midpoint center_ne_vertex midpoint_ne_vertex)
open R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.Vertex (vertex)
open R2CCyclicCoverIdentification (betaC betaC_continuous)
open WPNativeBolzaEvaluation (systole systole_pos)
open AxisGeometry (axisLine axis_zero axis_half)
open Octagon (project normalization beta_project)

private theorem normalization_unique (A B : Normalization) (q : R2EOctagonBelyiSide.Action.TriangleQuotient) :
    A.map q = B.map q := by
  let E := A.map.symm.trans B.map
  have hE (p) : E (A.map p) = B.map p := by
    change B.map (A.map.symm (A.map p)) = B.map p
    rw [A.map.symm_apply_apply]
  have hinfty : E OnePoint.infty = OnePoint.infty := by
    exact (congrArg E A.vertex_infty.symm).trans ((hE (pTriangle vertex)).trans B.vertex_infty)
  have h0 : E ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    exact (congrArg E A.center_zero.symm).trans ((hE (pTriangle center)).trans B.center_zero)
  have h1 : E ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    exact (congrArg E A.midpoint_one.symm).trans ((hE (pTriangle midpoint)).trans B.midpoint_one)
  obtain ⟨a, b, _, he⟩ := SpectralTrace.NativeDeckLiftSphereAffine.exists_affine_of_fixes_infty
    E.toHomeomorph hinfty E.contMDiff E.symm.contMDiff
  have hb : b = 0 := by simpa using OnePoint.coe_injective ((he 0).symm.trans h0)
  have ha : a = 1 := by simpa [hb] using OnePoint.coe_injective ((he 1).symm.trans h1)
  have he' (z : OnePoint ℂ) : E z = z := by
    induction z using OnePoint.rec with
    | infty => exact hinfty
    | coe w => simpa [ha, hb] using he w
  exact (he' (A.map q)).symm.trans (hE q)

private theorem normalized_axis_real (A : Normalization) :
    ∀ t ∈ Icc 0 (systole / 2), ∃ w : ℂ, w.im = 0 ∧
      A.map (pTriangle (axisLine t)) = (w : OnePoint ℂ) := by
  obtain ⟨F, hAxis, ⟨c, hc, hFc⟩, _⟩ := TriangleDiskCoordinate.exists_disk_conformalSphere
  have hp : 0 ≤ systole / 2 := div_nonneg systole_pos.le (by norm_num)
  obtain ⟨a, ha, hFa⟩ := hAxis 0 (left_mem_Icc.mpr hp)
  obtain ⟨b, hb, hFb⟩ := hAxis (systole / 2) (right_mem_Icc.mpr hp)
  rw [axis_zero] at hFa
  rw [axis_half] at hFb
  have hne {p q : R2EOctagonBelyiSide.Action.TriangleQuotient} {x y : ℂ}
      (hx : F p = (x : OnePoint ℂ)) (hy : F q = (y : OnePoint ℂ)) (h : p ≠ q) :
      x ≠ y := by
    intro he
    exact h (F.injective (hx.trans ((congrArg ((↑) : ℂ → OnePoint ℂ) he).trans hy.symm)))
  obtain ⟨M, hm0, hm1, hminfty, hM⟩ :=
    CircleCrossRatio.exists_normalization ha hb hc (hne hFa hFb center_ne_midpoint)
      (hne hFa hFc center_ne_vertex) (hne hFb hFc midpoint_ne_vertex)
  let N : Normalization :=
    ⟨F.trans M, (congrArg M hFa).trans hm0, (congrArg M hFb).trans hm1,
      (congrArg M hFc).trans hminfty⟩
  intro t ht
  obtain ⟨z, hz, hFz⟩ := hAxis t ht
  have hzc : z ≠ c := by
    intro h
    have he : pTriangle (axisLine t) = pTriangle vertex :=
      F.injective (hFz.trans ((congrArg ((↑) : ℂ → OnePoint ℂ) h).trans hFc.symm))
    exact TriangleDiskCoordinate.half_axis_ne_vertex ht he
  obtain ⟨w, hw, hMw⟩ := hM z hz hzc
  exact ⟨w, hw, (normalization_unique A N _).trans ((congrArg M hFz).trans hMw)⟩

/-- The fourth-power coordinate follows the ordinary real interval between
its two marked values. The interval bounds use injectivity of the arc. -/
theorem betaOct_axis_interval (A : Normalization) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 (systole / 2)) ∧
      f 0 = 0 ∧ f (systole / 2) = 1 ∧
      MapsTo f (Icc 0 (systole / 2)) (Icc 0 1) ∧
      InjOn f (Icc 0 (systole / 2)) ∧
      ∀ t ∈ Icc 0 (systole / 2), betaOct A (pOct (axisLine t)) = ((f t : ℂ) : OnePoint ℂ) := by
  let q (t : ℝ) := betaOct A (pOct (axisLine t))
  let f (t : ℝ) := (finiteChart (q t)).re
  have hq (t : ℝ) (ht : t ∈ Icc 0 (systole / 2)) :
      q t = ((f t : ℂ) : OnePoint ℂ) := by
    obtain ⟨w, hw, he⟩ := normalized_axis_real A t ht
    have he' : q t = (w : OnePoint ℂ) := by
      simpa only [q, betaOct, Function.comp_apply, triangleMap_pOct] using he
    have hf : (f t : ℂ) = w := by
      change (((finiteChart (q t)).re : ℝ) : ℂ) = w
      rw [he', finiteChart_coe]
      exact Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hw.symm)
    rw [hf]
    exact he'
  have hqc : Continuous q := A.map.continuous.comp
    (triangleMap_continuous.comp ((ThinPartEmbeddedCollar.ambientProjection_continuous
      octagonGroup).comp AxisGeometry.axis_isometry.continuous))
  have hf' : ContinuousOn (fun t => (f t : ℂ)) (Icc 0 (systole / 2)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
      (hqc.continuousOn.congr (fun t ht => (hq t ht).symm))
  have hf : ContinuousOn f (Icc 0 (systole / 2)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp_continuousOn hf'
  have hp : 0 ≤ systole / 2 := div_nonneg systole_pos.le (by norm_num)
  have h0 : f 0 = 0 := by
    have hq0 : q 0 = ((0 : ℂ) : OnePoint ℂ) := by
      simpa only [q, betaOct, Function.comp_apply, triangleMap_pOct, axis_zero]
        using A.center_zero
    simp [f, hq0, finiteChart_coe]
  have h1 : f (systole / 2) = 1 := by
    have hq1 : q (systole / 2) = ((1 : ℂ) : OnePoint ℂ) := by
      simpa only [q, betaOct, Function.comp_apply, triangleMap_pOct, axis_half]
        using A.midpoint_one
    simp [f, hq1, finiteChart_coe]
  obtain ⟨F, _, _, hF⟩ := TriangleDiskCoordinate.exists_disk_conformalSphere
  have hi : InjOn f (Icc 0 (systole / 2)) := by
    intro s hs t ht hh
    apply hF hs ht
    apply congrArg F
    apply A.map.injective
    have he := (hq s hs).trans
      ((congrArg (fun x : ℝ => ((x : ℂ) : OnePoint ℂ)) hh).trans (hq t ht).symm)
    change A.map (pTriangle (axisLine s)) = A.map (pTriangle (axisLine t))
    simpa only [q, betaOct, Function.comp_apply, triangleMap_pOct] using he
  refine ⟨f, hf, h0, h1, ?_, hi, hq⟩
  intro t ht
  constructor
  · by_contra! hn
    have hU : Icc t (systole / 2) ⊆ Icc 0 (systole / 2) :=
      Icc_subset_Icc ht.1 le_rfl
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.2 (hf.mono hU)
      (show 0 ∈ Icc (f t) (f (systole / 2)) from ⟨hn.le, by rw [h1]; norm_num⟩)
    have he := hi (hU hs) (left_mem_Icc.mpr hp) (hs0.trans h0.symm)
    have ht0 : t = 0 := le_antisymm (he ▸ hs.1) ht.1
    exact hn.ne ((congrArg f ht0).trans h0)
  · by_contra! hn
    have hU : Icc 0 t ⊆ Icc 0 (systole / 2) := Icc_subset_Icc le_rfl ht.2
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht.1 (hf.mono hU)
      (show 1 ∈ Icc (f 0) (f t) from ⟨by rw [h0]; norm_num, hn.le⟩)
    have he := hi (hU hs) (right_mem_Icc.mpr hp) (hs1.trans h1.symm)
    have ht1 : t = systole / 2 := le_antisymm ht.2 (he ▸ hs.2)
    exact hn.ne ((congrArg f ht1).trans h1).symm

/-- The fixed C7 comparison specializes the same normalized axis readout. -/
theorem beta_axis_interval :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 (systole / 2)) ∧
      f 0 = 0 ∧ f (systole / 2) = 1 ∧
      MapsTo f (Icc 0 (systole / 2)) (Icc 0 1) ∧
      InjOn f (Icc 0 (systole / 2)) ∧
      ∀ t ∈ Icc 0 (systole / 2), betaC (project (axisLine t)) = ((f t : ℂ) : OnePoint ℂ) := by
  obtain ⟨f, hcont, h0, h1, hmap, hinj, h⟩ := betaOct_axis_interval normalization
  refine ⟨f, hcont, h0, h1, hmap, hinj, ?_⟩
  intro t ht
  exact (beta_project _).trans (h t ht)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisRealValues

#print axioms Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisRealValues.betaOct_axis_interval
#print axioms Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisRealValues.beta_axis_interval

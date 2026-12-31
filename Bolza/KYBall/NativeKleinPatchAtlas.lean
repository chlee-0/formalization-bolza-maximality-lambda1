/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinPatch

/-! Analytic compatibility and native density for the marked Klein patches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinPatchAtlas

open Bundle Filter GluedCurve Set Topology
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open KleinTrialCoordinateSwap (swap)
open NativeKleinMetric (point upperPoint)
open NativeKleinPatch (chart disk chart_target_subset inverse_germ)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open KleinDensity (d)
open Integrals.KleinFermiChart (toFermi)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

private theorem coordinates_analytic (z : ℍ) :
    ContMDiffAt C P ω KleinOctagonMirrors.coordinates z := by
  have hco : ContMDiffAt C C ω ((↑) : ℍ → ℂ) z :=
    ThinPartFermiCovering.coe_analytic.contMDiffAt
  have hr : ContDiffAt ℝ ω Complex.reCLM (z : ℂ) := Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ω Complex.imCLM (z : ℂ) := Complex.imCLM.contDiff.contDiffAt
  have hx : ContMDiffAt C 𝓘(ℝ, ℝ) ω UpperHalfPlane.re z := hr.contMDiffAt.comp z hco
  have hy : ContMDiffAt C 𝓘(ℝ, ℝ) ω UpperHalfPlane.im z := hi.contMDiffAt.comp z hco
  have hN : (fun y : ℍ => Complex.normSq (y : ℂ)) =
      UpperHalfPlane.re * UpperHalfPlane.re + UpperHalfPlane.im * UpperHalfPlane.im := by
    funext y
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Pi.add_apply, Pi.mul_apply]
  have hn : ContMDiffAt C 𝓘(ℝ, ℝ) ω
      (fun y : ℍ => Complex.normSq (y : ℂ)) z :=
    hN.symm ▸ (hx.mul hx).add (hy.mul hy)
  have hOne : ContMDiffAt C 𝓘(ℝ, ℝ) ω (fun _ : ℍ => (1 : ℝ)) z := contMDiffAt_const
  have hTwo : ContMDiffAt C 𝓘(ℝ, ℝ) ω (fun _ : ℍ => (2 : ℝ)) z := contMDiffAt_const
  have hd := hn.add hOne
  have hn' : Complex.normSq (z : ℂ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg (z : ℂ)) zero_lt_one).ne'
  rw [funext KleinOctagonMirrors.coordinates_eq]
  exact ((hn.sub hOne).div₀ hd hn').prodMk_space ((hTwo.mul hx).div₀ hd hn')

private theorem toFermi_analytic {p : Plane} (hp : 0 < d p) :
    ContDiffAt ℝ ω toFermi p := by
  let w : Plane → ℂ := Complex.equivRealProdCLM.symm ∘ KleinDensity.coordinates
  have hd : ContDiffAt ℝ ω d p :=
    ((contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub
      (contDiff_snd.mul contDiff_snd)).contDiffAt
  have hb : ContDiffAt ℝ ω KleinDensity.denominator p :=
    (contDiff_const.sub contDiff_snd).contDiffAt
  have hne := (KleinDensity.denominator_pos p hp).ne'
  have hK : ContDiffAt ℝ ω KleinDensity.coordinates p :=
    (contDiff_fst.contDiffAt.div hb hne).prodMk ((hd.sqrt hp.ne').div hb hne)
  have hw : ContDiffAt ℝ ω w p := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p hK
  have hIm : 0 < (w p).im := by
    change 0 < (Complex.equivRealProdCLM.symm (KleinDensity.coordinates p)).im
    rw [Complex.equivRealProdCLM_symm_apply]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact (KleinDensity.lift p hp).im_pos
  exact (ThinPartFermiCovering.inverseAmbient_analytic 1 (w p) hIm).comp p hw

private theorem upperPoint_analytic {p : Plane} (hp : p ∈ disk) :
    ContMDiffAt P C ω upperPoint p := by
  have hq : 0 < d (swap p) := by
    change 0 < 1 - p.2 * p.2 - p.1 * p.1
    change 0 < 1 - p.1 * p.1 - p.2 * p.2 at hp
    linarith
  have hψ : ContDiffAt ℝ ω (toFermi ∘ swap) p :=
    (toFermi_analytic hq).comp p swap.contDiff.contDiffAt
  exact ((ThinPartFermiCovering.lift_analytic 1).contMDiffAt).comp p hψ.contMDiffAt

/-- Conjugating an upper half plane isometry into the literal Klein disk
gives a real analytic coordinate change throughout that disk. -/
theorem contDiffAt_coordinateChange (J : ℍ ≃ᵢ ℍ) {p : Plane} (hp : p ∈ disk) :
    ContDiffAt ℝ ω (KleinOctagonMirrors.coordinates ∘ J ∘ upperPoint) p := by
  have hJ := (ThinPartIsometryAnalytic.isometry_analytic J).contMDiffAt (x := upperPoint p)
  exact contMDiffAt_iff_contDiffAt.mp
    ((coordinates_analytic (J (upperPoint p))).comp p (hJ.comp p (upperPoint_analytic hp)))

/-- Actual marked Klein charts belong to the original real-analytic atlas. -/
theorem chart_maximal (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) :
    chart G I z ∈ IsManifold.maximalAtlas P ω Space := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · intro y hy
    let L := (G.localDiffeo (I z)).localInverse
    have hy' : y ∈ L.source := hy.1
    have hL := (G.localDiffeo (I z)).contMDiffOn_localInverse.contMDiffAt
      (L.open_source.mem_nhds hy')
    have hI := (ThinPartIsometryAnalytic.isometry_analytic I.symm).contMDiffAt
      (x := L y)
    exact ((coordinates_analytic (I.symm (L y))).comp y (hI.comp y hL)).contMDiffWithinAt
  · intro p hp
    have hU := upperPoint_analytic (chart_target_subset G I z hp)
    have hI := (ThinPartIsometryAnalytic.isometry_analytic I).contMDiffAt
      (x := upperPoint p)
    have hPr := (G.localDiffeo (I (upperPoint p))).contMDiffAt
    have h := hPr.comp p (hI.comp p hU)
    exact (h.congr_of_eventuallyEq (inverse_germ G I z hp)).contMDiffWithinAt

/-- The inverse chart has the same native Gram density as its actual lift. -/
theorem chart_density (G : Geometry) (I : ℍ ≃ᵢ ℍ) (z : ℍ) {p : Plane}
    (hp : p ∈ (chart G I z).target) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    ThinPartSourceChartGram.density (chart G I z).symm p = KleinNativeVolume.areaDensity p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have he := inverse_germ G I z hp
  have hd := he.mfderiv_eq (I := P) (I' := P)
  have hv := he.self_of_nhds
  have hg : ThinPartSourceChartGram.gram (chart G I z).symm p =
      ThinPartSourceChartGram.gram (point G I) p := by
    unfold ThinPartSourceChartGram.gram
    rw [hd, hv]
    rfl
  rw [ThinPartSourceChartGram.density, hg]
  exact NativeKleinMetric.density G I (chart_target_subset G I z hp)

end Bolza.KYBall.NativeKleinPatchAtlas

#print axioms Bolza.KYBall.NativeKleinPatchAtlas.chart_maximal
#print axioms Bolza.KYBall.NativeKleinPatchAtlas.chart_density

#print axioms Bolza.KYBall.NativeKleinPatchAtlas.contDiffAt_coordinateChange

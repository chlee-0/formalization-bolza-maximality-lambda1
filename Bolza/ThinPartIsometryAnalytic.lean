/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartDeckMetric

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartIsometryAnalytic
open Topology Set Filter Bundle
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi ThinPartFermiCovering ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

/-- Two additional fixed target anchors, together with the library point i. -/
def highAnchor : ℍ := ⟨⟨0,2⟩,by norm_num⟩
def sideAnchor : ℍ := ⟨⟨1,1⟩,by norm_num⟩

/-- The literal analytic rational expression for a hyperbolic cosh-distance. -/
def probe (a : ℍ) (z : ℂ) : ℝ :=
  ((z.re-a.re)^2+z.im^2+a.im^2)/(2*z.im*a.im)

theorem probe_coe (a z : ℍ) : probe a (z : ℂ) = Real.cosh (dist z a) :=
  (UpperHalfPlane.cosh_dist' z a).symm

theorem probe_contDiffAt (a : ℍ) (z : ℂ) (hz : 0 < z.im) :
    ContDiffAt ℝ ω (probe a) z := by
  have hr : ContDiffAt ℝ ω (fun u : ℂ => u.re-a.re) z :=
    Complex.reCLM.contDiff.contDiffAt.sub contDiffAt_const
  have hi : ContDiffAt ℝ ω (fun u : ℂ => u.im) z := Complex.imCLM.contDiff.contDiffAt
  exact ((hr.pow 2).add (hi.pow 2) |>.add contDiffAt_const).div
    ((contDiffAt_const.mul hi).mul contDiffAt_const) (by positivity)

/-- The pulled-back probes retain their literal isometry preimage anchors. -/
theorem pull_probe (g : ℍ ≃ᵢ ℍ) (a z : ℍ) :
    probe (g.symm a) (z : ℂ) = probe a (g z : ℂ) := by
  rw [probe_coe,probe_coe]
  simpa only [g.apply_symm_apply] using congrArg Real.cosh (g.dist_eq z (g.symm a)).symm

def denominator (g : ℍ ≃ᵢ ℍ) (z : ℂ) : ℝ :=
  4*probe (g.symm highAnchor) z - 2*probe (g.symm UpperHalfPlane.I) z

/-- Two distinct imaginary anchors recover a strictly positive inverse height. -/
theorem denominator_eq (g : ℍ ≃ᵢ ℍ) (z : ℍ) :
    denominator g (z : ℂ) = 3/(g z).im := by
  unfold denominator
  rw [pull_probe,pull_probe]
  change 4*((((g z).re-0)^2+(g z).im^2+2^2)/(2*(g z).im*2)) -
    2*((((g z).re-0)^2+(g z).im^2+1^2)/(2*(g z).im*1)) = 3/(g z).im
  field_simp [(g z).im_ne_zero]
  <;> ring

def height (g : ℍ ≃ᵢ ℍ) (z : ℂ) : ℝ := 3/denominator g z

theorem height_eq (g : ℍ ≃ᵢ ℍ) (z : ℍ) : height g (z : ℂ) = (g z).im := by
  rw [height,denominator_eq]
  field_simp [(g z).im_ne_zero]
  <;> ring

def horizontal (g : ℍ ≃ᵢ ℍ) (z : ℂ) : ℝ :=
  height g z * (probe (g.symm UpperHalfPlane.I) z - probe (g.symm sideAnchor) z) + 1/2

/-- The third anchor recovers the actual real coordinate. -/
theorem horizontal_eq (g : ℍ ≃ᵢ ℍ) (z : ℍ) : horizontal g (z : ℂ) = (g z).re := by
  unfold horizontal
  rw [height_eq,pull_probe,pull_probe]
  change (g z).im * (((((g z).re-0)^2+(g z).im^2+1^2)/(2*(g z).im*1)) -
    ((((g z).re-1)^2+(g z).im^2+1^2)/(2*(g z).im*1))) + 1/2 = (g z).re
  field_simp [(g z).im_ne_zero]
  <;> ring

def expression (g : ℍ ≃ᵢ ℍ) (z : ℂ) : ℂ :=
  Complex.ofReal (horizontal g z) + Complex.ofReal (height g z) * Complex.I

/-- The rational reconstruction is exactly the original isometry on all of ℍ. -/
theorem expression_eq (g : ℍ ≃ᵢ ℍ) (z : ℍ) : expression g (z : ℂ) = (g z : ℂ) := by
  rw [expression,horizontal_eq,height_eq]
  exact Complex.re_add_im (g z : ℂ)

/-- Only the proved positive denominator is used in the real analytic reconstruction. -/
theorem expression_contDiffAt (g : ℍ ≃ᵢ ℍ) (z : ℍ) :
    ContDiffAt ℝ ω (expression g) (z : ℂ) := by
  have h1 := probe_contDiffAt (g.symm UpperHalfPlane.I) (z : ℂ) z.im_pos
  have h2 := probe_contDiffAt (g.symm highAnchor) (z : ℂ) z.im_pos
  have h3 := probe_contDiffAt (g.symm sideAnchor) (z : ℂ) z.im_pos
  have hd : ContDiffAt ℝ ω (denominator g) (z : ℂ) :=
    (contDiffAt_const.mul h2).sub (contDiffAt_const.mul h1)
  have hn : denominator g (z : ℂ) ≠ 0 := by
    rw [denominator_eq]
    exact div_ne_zero (by norm_num) (g z).im_ne_zero
  have hh : ContDiffAt ℝ ω (height g) (z : ℂ) := contDiffAt_const.div hd hn
  have hr : ContDiffAt ℝ ω (horizontal g) (z : ℂ) := (hh.mul (h1.sub h3)).add contDiffAt_const
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ) hr).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (z : ℂ) hh).mul contDiffAt_const)

/-- Every actual native hyperbolic isometry is real analytic in the installed atlas. -/
theorem isometry_analytic (g : ℍ ≃ᵢ ℍ) : ContMDiff C C ω g := by
  have hc : ContMDiff C C ω (fun z : ℍ => expression g (z : ℂ)) :=
    fun z => (expression_contDiffAt g z).contMDiffAt.comp z (coe_analytic z)
  have he : (fun z : ℍ => expression g (z : ℂ)) = (fun z : ℍ => (g z : ℂ)) :=
    funext (expression_eq g)
  rw [he] at hc
  intro z
  refine contMDiffAt_iff_target.mpr ⟨g.continuous.continuousAt,?_⟩
  exact hc z

/-- The earlier actual native-action analyticity input is now derived for every subgroup. -/
theorem groups_analytic (Γ : Subgroup (ℍ ≃ᵢ ℍ)) : AnalyticAction Γ :=
  fun g => isometry_analytic (g : ℍ ≃ᵢ ℍ)

/-- Native distance isometry alone now gives the entire actual bilinear tangent metric law. -/
theorem tangent_metric (g : ℍ ≃ᵢ ℍ) (z : ℍ) (v u : TangentSpace C z) :
    upperMetric (g z) (realTangent (g z) (mfderiv C C g z v))
      (realTangent (g z) (mfderiv C C g z u)) = upperMetric z (realTangent z v) (realTangent z u) :=
  ThinPartAmbientMetric.isometry_metric g ((isometry_analytic g).of_le (by simp)) z v u

section
variable {M : Type*} [PseudoEMetricSpace M] (pr : ℍ → M)
variable (hp : ∀ z, ∀ᶠ w in 𝓝 z, edist (pr z) (pr w) = edist z w)
include hp

/-- All constructed metric deck maps are real analytic, with no independent smoothness premise. -/
theorem deck_analytic (g : deck pr) : ContMDiff C C ω (g : ℍ ≃ₜ ℍ) :=
  isometry_analytic (ThinPartDeckMetric.representation pr hp g)

/-- The full constructed native source quotient has its actual analytic manifold structure. -/
theorem source_manifold (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    let Γ := ThinPartDeckMetric.nativeGroup pr hp
    let h := ThinPartDeckMetric.native_localDisjoint pr hp cov surj
    letI := chartedSpace Γ h
    IsManifold P ω (Ambient Γ) := by
  dsimp only
  let Γ := ThinPartDeckMetric.nativeGroup pr hp
  let h := ThinPartDeckMetric.native_localDisjoint pr hp cov surj
  letI := chartedSpace Γ h
  exact analytic_manifold Γ h (groups_analytic Γ)

/-- The actual projection to that native quotient is analytic in its constructed atlas. -/
theorem source_projection_analytic (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    let Γ := ThinPartDeckMetric.nativeGroup pr hp
    let h := ThinPartDeckMetric.native_localDisjoint pr hp cov surj
    letI := chartedSpace Γ h
    ContMDiff C P ω (ambientProjection Γ) := by
  dsimp only
  let Γ := ThinPartDeckMetric.nativeGroup pr hp
  let h := ThinPartDeckMetric.native_localDisjoint pr hp cov surj
  letI := chartedSpace Γ h
  exact projection_analytic Γ h (groups_analytic Γ)

end

/-- A nonidentity actual unit dilation exercises analyticity and actual tangent metric preservation. -/
theorem genuine_unit_dilation :
    ∃ g : ℍ ≃ᵢ ℍ, g ≠ 1 ∧ ContMDiff C C ω g ∧
      dist UpperHalfPlane.I (g UpperHalfPlane.I) = 1 ∧
      ∀ (z : ℍ) (v u : TangentSpace C z),
        upperMetric (g z) (realTangent (g z) (mfderiv C C g z v))
          (realTangent (g z) (mfderiv C C g z u)) = upperMetric z (realTangent z v) (realTangent z u) := by
  let g := ThinPartUniformizingAction.nativeSL2 (ThinPartUniformizingAction.periodMatrix 1)
  have hd : dist UpperHalfPlane.I (g UpperHalfPlane.I) = 1 :=
    ThinPartUniformizingAction.periodMatrix_displacement 1 (by norm_num)
  refine ⟨g,?_,isometry_analytic g,hd,tangent_metric g⟩
  intro he
  rw [he] at hd
  simpa using hd

end Bolza.ThinPartIsometryAnalytic

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceMetricRegularity
public import Bolza.ThinPartSourceChartGram
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceSmoothDensity
open Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane
open ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
section Gram
variable [RiemannianBundle (fun q : M => TangentSpace P q)]
variable [IsContMDiffRiemannianBundle P ω Plane (fun q : M => TangentSpace P q)]
/-- Actual differentiated coordinate vectors give smooth Gram entries in the installed analytic metric. -/
theorem gram_entry_smooth (f : Plane → M) (hf : ContMDiff P P ω f) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p => ThinPartSourceChartGram.gram f p i j) := by
  have hs (v : Plane) : ContMDiff P (P).tangent ∞
      (fun p : Plane => (⟨p,v⟩ : TangentBundle P Plane)) := by
    intro p
    rw [contMDiffAt_section_iff]
    simpa only [trivializationAt_model_space_apply] using
      (contMDiff_const : ContMDiff P P ∞ (fun _ : Plane => v)) p
  have ht : ContMDiff (P).tangent (P).tangent ∞ (tangentMap P P f) :=
    hf.contMDiff_tangentMap (by simp)
  have hv (v : Plane) : ContMDiff P (P).tangent ∞
      (fun p : Plane => (⟨f p,mfderiv P P f p v⟩ : TangentBundle P M)) :=
    ht.comp (hs v)
  exact ((hv (ThinPartFermiMetricVolume.coordinateVector i)).inner_bundle
    (hv (ThinPartFermiMetricVolume.coordinateVector j))).contDiff
end Gram
/-- Scalar positive-root calculus and descent through actual analytic local inverses.
The source consumer below constructs the Gram field rather than assuming its regularity. -/
theorem density_descent_smooth (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)
    (sf : Function.Surjective f) (sigma : M → ℝ) (hpos : ∀ q,0<sigma q)
    (G : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j,ContDiff ℝ ∞ (fun p => G p i j))
    (hdet : ∀ p,(G p).det=(sigma (f p))^2*(Real.cosh p.1)^2) : ContMDiff P IR ∞ sigma := by
  have hp (p : Plane) : 0 < (G p).det := by
    rw [hdet]
    exact mul_pos (pow_pos (hpos _) _) (pow_pos (Real.cosh_pos _) _)
  have he (p : Plane) : sigma (f p)=Real.sqrt ((G p).det)/Real.cosh p.1 := by
    rw [hdet,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hpos _).le,
      Real.sqrt_sq (Real.cosh_pos _).le,mul_div_cancel_right₀ _ (Real.cosh_pos _).ne']
  have hD : ContDiff ℝ ∞ (fun p => (G p).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hC : ContDiff ℝ ∞ (fun p : Plane => Real.cosh p.1) := by fun_prop
  have hh : ContMDiff P IR ∞ (sigma ∘ f) := by
    rw [contMDiff_iff_contDiff]
    have hf : sigma ∘ f = (fun p => Real.sqrt ((G p).det)/Real.cosh p.1) := funext he
    rw [hf]
    exact (hD.sqrt (fun p => (hp p).ne')).div hC (fun p => (Real.cosh_pos _).ne')
  intro q
  obtain ⟨p,rfl⟩ := sf q
  let g := (sm p).localInverse
  have hg : ContMDiffAt P P ∞ g (f p) := (sm p).contMDiffAt_localInverse.of_le (by simp)
  have hlocal : (sigma ∘ f) ∘ g =ᶠ[𝓝 (f p)] sigma := by
    filter_upwards [(sm p).localInverse_eventuallyEq_right] with y hy
    exact congrArg sigma hy
  exact ((hh _).comp (f p) hg).congr_of_eventuallyEq hlocal.symm

/-- Positive trace/determinant recovery followed by genuine local-inverse descent.
This calculus helper does not assert that a freely supplied Gram field comes
from the actual deformed metric. The concrete consumer must derive that field. -/
theorem phi_descent (f : Plane → M) (sm : IsLocalDiffeomorph P P ω f)
    (sf : Function.Surjective f) (phi m : M → ℝ) (hm : ∀ q,m q<1)
    (G : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ i j,ContDiff ℝ ∞ (fun p => G p i j))
    (hdet : ∀ p,(G p).det=
      (Real.exp (2*phi (f p))*(1-m (f p)))^2*(Real.cosh p.1)^2)
    (htrace : ∀ p,G p 0 0+G p 1 1/(Real.cosh p.1)^2=
      2*Real.exp (2*phi (f p))*(1+m (f p))) : ContMDiff P IR ∞ phi := by
  let sigma := fun q => Real.exp (2*phi q)*(1-m q)
  have hpos (q : M) : 0<sigma q := mul_pos (Real.exp_pos _) (sub_pos.mpr (hm q))
  have hs : ContMDiff P IR ∞ sigma :=
    density_descent_smooth f sm sf sigma hpos G hG hdet
  have hC : ContDiff ℝ ∞ (fun p : Plane => Real.cosh p.1) := by fun_prop
  have hT : ContDiff ℝ ∞ (fun p => G p 0 0+G p 1 1/(Real.cosh p.1)^2) :=
    (hG 0 0).add ((hG 1 1).div (hC.pow 2) (fun p => pow_ne_zero _ (Real.cosh_pos _).ne'))
  have hsf : ContDiff ℝ ∞ (sigma ∘ f) :=
    (hs.comp (sm.contMDiff.of_le (by simp))).contDiff
  have hq : ContDiff ℝ ∞ (fun p => Real.exp (2*phi (f p))) := by
    have h2 : ContDiff ℝ ∞ (fun p => 2*sigma (f p)) := contDiff_const.mul hsf
    have H := (hT.add h2).div_const 4
    convert H using 1
    ext p
    dsimp only [Function.comp_def,sigma]
    rw [htrace]
    ring
  have hh : ContMDiff P IR ∞ (phi ∘ f) := by
    rw [contMDiff_iff_contDiff]
    have H := (hq.log (fun p => (Real.exp_pos _).ne')).div_const 2
    convert H using 1
    ext p
    simp only [Real.log_exp,Function.comp_def]
    ring
  intro q
  obtain ⟨p,rfl⟩ := sf q
  let g := (sm p).localInverse
  have hg : ContMDiffAt P P ∞ g (f p) := (sm p).contMDiffAt_localInverse.of_le (by simp)
  have hlocal : (phi ∘ f) ∘ g =ᶠ[𝓝 (f p)] phi := by
    filter_upwards [(sm p).localInverse_eventuallyEq_right] with y hy
    exact congrArg phi hy
  exact ((hh _).comp (f p) hg).congr_of_eventuallyEq hlocal.symm

variable (g0 gh : RiemannianBundle (fun q : M => TangentSpace P q))
  (pr0 : ℍ → M) (sm0 : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr0)
  (hg0 : letI := g0; ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr0 z u) (mfderiv 𝓘(ℝ,ℂ) P pr0 z v) =
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z u)
        (ThinPartFermiCovering.realTangent z v))
  (prh : ℍ → M) (smh : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω prh)
  (hgh : letI := gh; ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) P prh z u) (mfderiv 𝓘(ℝ,ℂ) P prh z v) =
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z u)
        (ThinPartFermiCovering.realTangent z v))

include sm0 hg0 smh hgh in
/-- The actual two cover metrics and their pointwise Gram ratio derive smooth density. -/
theorem source_density_smooth (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (sigma : M → ℝ) (hpos : ∀ q,0<sigma q)
    (hdet : ∀ q (v : Fin 2 → TangentSpace P q),
      Matrix.det (fun a b => gh.g.inner q (v a) (v b)) =
      (sigma q)^2 * Matrix.det (fun a b => g0.g.inner q (v a) (v b))) :
    ContMDiff P IR ∞ sigma := by
  let f := pr0 ∘ lift 1
  have sm : IsLocalDiffeomorph P P ω f := ThinPartSourceMetricRegularity.cover_local pr0 sm0
  have sf : Function.Surjective f := sp0.comp (ThinPartFermi.homeomorph 1 one_ne_zero).surjective
  letI := gh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hgh sph
  let G := fun p => ThinPartSourceChartGram.gram f p
  have hG (i j : Fin 2) : ContDiff ℝ ∞ (fun p => G p i j) :=
    gram_entry_smooth f sm.contMDiff i j
  apply density_descent_smooth f sm sf sigma hpos G hG
  intro p
  have H := hdet (f p) (fun i => mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i))
  change (G p).det = (sigma (f p))^2 * _ at H
  rw [H]
  congr 1
  have hb (i j : Fin 2) : g0.g.inner (f p)
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i))
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector j)) =
      ThinPartFermiCurvature.metric p (ThinPartFermiMetricVolume.coordinateVector i)
        (ThinPartFermiMetricVolume.coordinateVector j) :=
    @ThinPartSourceMetricRegularity.cover_pairing M _ _ _ g0 pr0 sm0 hg0 p
      (ThinPartFermiMetricVolume.coordinateVector i) (ThinPartFermiMetricVolume.coordinateVector j)
  rw [show (fun i j => g0.g.inner (f p)
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i))
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector j))) =
      (fun i j => ThinPartFermiCurvature.metric p (ThinPartFermiMetricVolume.coordinateVector i)
        (ThinPartFermiMetricVolume.coordinateVector j)) from funext (fun i => funext (hb i))]
  rw [Matrix.det_fin_two]
  norm_num [ThinPartFermiCurvature.metric,ThinPartFermiMetricVolume.coordinateVector,
    ThinPartCollarCylinder.metric]
end Bolza.LocalMaximalitySourceSmoothDensity

run_cmd do
  for name in [``Bolza.LocalMaximalitySourceSmoothDensity.gram_entry_smooth,
      ``Bolza.LocalMaximalitySourceSmoothDensity.density_descent_smooth,
      ``Bolza.LocalMaximalitySourceSmoothDensity.source_density_smooth,
      ``Bolza.LocalMaximalitySourceSmoothDensity.phi_descent] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in theorem type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"

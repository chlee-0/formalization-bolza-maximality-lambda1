/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.KYBall.EnergyIntegrability
import Bolza.TheoryTop.Trace.EnergySymmetry

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.EnergyMemberForms

open MeasureTheory GluedCurve Bundle WPNativeBolzaEvaluation NativeRegionTwoFamily EnergyIntegral
open scoped Manifold ContDiff ComplexConjugate InnerProductSpace

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
  {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs}

local notation "vol" => BolzaSpectralInput.nativeVolume G

private theorem integral_base_eq (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hD : ∀ f, MemLp (D f) 2 vol) (f g : Reference.H1 G A) :
    NonlinearForm.integralForm vol D hD f g = ∫ p, base (D f p) (D g p) ∂vol := by
  rw [NonlinearForm.integralForm_apply, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change 4 * ⟪D f p, D g p⟫_ℝ = base (D f p) (D g p)
    rw [real_inner_eq_re_inner ℂ]
    change 4 * (D g p * conj (D f p)).re = base (D f p) (D g p)
    simp [base, Complex.mul_re]
    <;> ring

private theorem member_symm (forms : Surface.Forms A m) (f g : Reference.H1 G A) :
    forms.Q f g = forms.Q g f := by
  rw [forms.q_eq, forms.q_eq]
  unfold Surface.energyIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun p => TheoryTop.Trace.Energy.kraw_symm G A x y f g p

private theorem member_diagonal (forms : Surface.Forms A m)
    (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ)) (f : Reference.H1 G A)
    (hraw : D f =ᵐ[vol] by
      letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
        G.metric G.projection G.localDiffeo G.pullback
      exact LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
        (ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
          G.projection_eq G.localDiffeo hg A f)) :
    forms.Q f f = NonlinearEnergy.energy vol (T3NativeFullEnergy.nativeMu G x y) (D f) := by
  rw [forms.q_eq]
  unfold Surface.energyIntegral NonlinearEnergy.energy
  apply integral_congr_ae
  filter_upwards [hraw] with p hp
  unfold Surface.energyDensity
  rw [NativeEnergyExpansion.kraw_density, hp]

private theorem deform_entry (forms : Surface.Forms A m)
    (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hD : ∀ f, MemLp (D f) 2 vol)
    (hdiag : ∀ f, forms.Q f f =
      NonlinearEnergy.energy vol (T3NativeFullEnergy.nativeMu G x y) (D f))
    (f g : Reference.H1 G A) :
    forms.Q f g =
      ∫ p, deform (T3NativeFullEnergy.nativeMu G x y p) (D f p) (D g p) ∂vol := by
  let ν := T3NativeFullEnergy.nativeMu G x y
  let k := Statement.k G x y
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hν := (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable (μ := vol)
  have hae := Statement.ae_le_k G hS x y
  let E := NonlinearForm.deformedGradient D ν
  have hE := NonlinearForm.deformed_memLp D hD ν k hk hk1 hν hae
  let Q := NonlinearForm.integralForm vol E hE
  have hQ (a : Reference.H1 G A) : forms.Q a a = Q a a := by
    rw [hdiag]
    exact ((NonlinearForm.integralForm_diag vol E hE a).trans
      (NonlinearForm.deformed_energy D ν k hk1 hae a)).symm
  have hsum := hQ (f + g)
  simp only [map_add, LinearMap.add_apply, member_symm forms g f] at hsum
  have hQsym : Q g f = Q f g := NonlinearForm.integralForm_symm vol E hE g f
  rw [hQsym] at hsum
  have hEq : forms.Q f g = Q f g := by linarith only [hsum, hQ f, hQ g]
  rw [hEq, integral_base_eq]
  apply integral_congr_ae
  filter_upwards [hae] with p hp
  exact transformed_pair (ν p) (D f p) (D g p) (hp.trans_lt hk1)

/-- The same complex coefficient map represents the base, member and smooth
frame gradients. Each equation is on the native full H1 space. -/
theorem readouts (forms : Surface.Forms A m) :
    ∃ D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ),
      (∀ f, MemLp (D f) 2 vol) ∧
      (∀ f g, Reference.energy G A f g = ∫ p, base (D f p) (D g p) ∂vol) ∧
      (∀ f g, forms.Q f g =
        ∫ p, deform (T3NativeFullEnergy.nativeMu G x y p) (D f p) (D g p) ∂vol) ∧
      (∀ f hf, D (Reference.lift G A f hf) =ᵐ[vol] Reference.gradient G f) := by
  obtain ⟨D, hD, hraw, _, hBase, _, _, hSmooth, _⟩ := T3NativeFullEnergy.admission G A
  refine ⟨D, hD, fun f g => (hBase f g).symm.trans (integral_base_eq D hD f g),
    deform_entry forms D hD (fun f => member_diagonal forms D f (hraw f)), hSmooth⟩

end Bolza.KYBall.EnergyMemberForms

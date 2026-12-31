/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollarTangent
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartWeightedDivergence
open Topology MeasureTheory Set Filter
open scoped ENNReal ContDiff Manifold
abbrev Plane := ℝ × ℝ

/-- Actual coordinate trace, written in the literal ordered product basis. -/
def divergence (V : Plane → Plane) (p : Plane) : ℝ :=
  fderiv ℝ (fun z => (V z).1) p (1,0) + fderiv ℝ (fun z => (V z).2) p (0,1)

def directional (f : Plane → ℝ) (V : Plane → Plane) (p : Plane) : ℝ := fderiv ℝ f p (V p)

/-- The literal chart-Gram density formula; no covariance assertion is built into the definition. -/
def weightedDivergence (ρ : Plane → ℝ) (V : Plane → Plane) (p : Plane) : ℝ :=
  divergence (fun z => ρ z • V z) p / ρ p

def weightedArea (ρ : Plane → ℝ) : Measure Plane := volume.withDensity (fun p => ENNReal.ofReal (ρ p))

theorem linear_components (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v.1*L (1,0)+v.2*L (0,1) := by
  have he : v = v.1 • (1,0)+v.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  rfl

theorem mul_direction (f g : Plane → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p v : Plane) :
    fderiv ℝ (fun z => f z*g z) p v = f p*fderiv ℝ g p v+g p*fderiv ℝ f p v := by
  rw [fderiv_fun_mul (hf p) (hg p)]
  simp only [IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul]

theorem divergence_continuous (V : Plane → Plane) (hV : ContDiff ℝ 1 V) : Continuous (divergence V) :=
  (((contDiff_fst.comp hV).continuous_fderiv (by simp)).clm_apply continuous_const).add
    (((contDiff_snd.comp hV).continuous_fderiv (by simp)).clm_apply continuous_const)

theorem directional_continuous (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (V : Plane → Plane) (hV : Continuous V) : Continuous (directional f V) :=
  (hf.continuous_fderiv (by simp)).clm_apply hV

/-- Actual coordinate Leibniz rule, retaining the full vector-direction derivative. -/
theorem divergence_smul (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (p : Plane) :
    divergence (fun z => f z • V z) p = f p*divergence V p+directional f V p := by
  change fderiv ℝ (fun z => f z*(V z).1) p (1,0)+
    fderiv ℝ (fun z => f z*(V z).2) p (0,1) = _
  have h1 : Differentiable ℝ (fun z => (V z).1) := by
    simpa only [Function.comp_def] using (contDiff_fst.comp hV).differentiable (by simp)
  have h2 : Differentiable ℝ (fun z => (V z).2) := by
    simpa only [Function.comp_def] using (contDiff_snd.comp hV).differentiable (by simp)
  rw [mul_direction f (fun z => (V z).1) (hf.differentiable (by simp)) h1,
    mul_direction f (fun z => (V z).2) (hf.differentiable (by simp)) h2]
  rw [directional,linear_components (fderiv ℝ f p) (V p)]
  unfold divergence
  ring

theorem directional_compact (f : Plane → ℝ) (hc : HasCompactSupport f) (V : Plane → Plane) :
    HasCompactSupport (directional f V) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro p hp
  by_contra hn
  have hd : fderiv ℝ f p = 0 := fderiv_of_notMem_tsupport ℝ hn
  apply hp
  change fderiv ℝ f p (V p) = 0
  rw [hd,IsZeroApply.zero_apply]

/-- A genuine compact set has a strict enclosing product box in actual coordinates. -/
theorem compact_box (K : Set Plane) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ K, -R < p.1 ∧ p.1 < R ∧ -R < p.2 ∧ p.2 < R := by
  obtain ⟨R,hR,hs⟩ := hK.isBounded.subset_ball_lt 0 (0 : Plane)
  refine ⟨R,hR,?_⟩
  intro p hp
  have hn : ‖p‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hs hp
  have h1 : |p.1| < R := lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using norm_fst_le p) hn
  have h2 : |p.2| < R := lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using norm_snd_le p) hn
  exact ⟨(abs_lt.mp h1).1,(abs_lt.mp h1).2,(abs_lt.mp h2).1,(abs_lt.mp h2).2⟩

/-- Reuse the pinned planar divergence theorem; compact fluxes have zero boundary terms. -/
theorem compact_divergence_integral (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc1 : HasCompactSupport (fun p => (V p).1))
    (hc2 : HasCompactSupport (fun p => (V p).2)) : (∫ p, divergence V p) = 0 := by
  obtain ⟨R,hR,hbox⟩ := compact_box _ (hc1.union hc2)
  let B : Set Plane := Icc (-R,-R) (R,R)
  have h1 : Continuous (fun p => fderiv ℝ (fun z => (V z).1) p (1,0)) :=
    ((contDiff_fst.comp hV).continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Continuous (fun p => fderiv ℝ (fun z => (V z).2) p (0,1)) :=
    ((contDiff_snd.comp hV).continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (divergence V) :=
    (h1.add h2).integrable_of_hasCompactSupport ((hc1.fderiv_apply ℝ (1,0)).add (hc2.fderiv_apply ℝ (0,1)))
  have hz1 (p : Plane) (hp : p ∉ B) : fderiv ℝ (fun z => (V z).1) p = 0 := by
    apply fderiv_of_notMem_tsupport ℝ
    intro hk
    have hb := hbox p (Or.inl hk)
    exact hp ⟨⟨hb.1.le,hb.2.2.1.le⟩,⟨hb.2.1.le,hb.2.2.2.le⟩⟩
  have hz2 (p : Plane) (hp : p ∉ B) : fderiv ℝ (fun z => (V z).2) p = 0 := by
    apply fderiv_of_notMem_tsupport ℝ
    intro hk
    have hb := hbox p (Or.inr hk)
    exact hp ⟨⟨hb.1.le,hb.2.2.1.le⟩,⟨hb.2.1.le,hb.2.2.2.le⟩⟩
  have hb1 (x : ℝ) : (V (x,R)).2 = 0 := by
    by_contra hn
    have hh := hbox (x,R) (Or.inr (subset_tsupport _ hn))
    exact (lt_irrefl R) hh.2.2.2
  have hb2 (x : ℝ) : (V (x,-R)).2 = 0 := by
    by_contra hn
    have hh := hbox (x,-R) (Or.inr (subset_tsupport _ hn))
    exact (lt_irrefl (-R)) hh.2.2.1
  have hb3 (y : ℝ) : (V (R,y)).1 = 0 := by
    by_contra hn
    have hh := hbox (R,y) (Or.inl (subset_tsupport _ hn))
    exact (lt_irrefl R) hh.2.1
  have hb4 (y : ℝ) : (V (-R,y)).1 = 0 := by
    by_contra hn
    have hh := hbox (-R,y) (Or.inl (subset_tsupport _ hn))
    exact (lt_irrefl (-R)) hh.1
  have ht := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p => (V p).1) (fun p => (V p).2)
    (fderiv ℝ (fun p => (V p).1)) (fderiv ℝ (fun p => (V p).2))
    (-R,-R) (R,R) (show (-R,-R) ≤ (R,R) from ⟨by linarith,by linarith⟩)
    (contDiff_fst.comp hV).continuous.continuousOn (contDiff_snd.comp hV).continuous.continuousOn
    (fun p _ => ((contDiff_fst.comp hV).differentiable (by simp) p).hasFDerivAt)
    (fun p _ => ((contDiff_snd.comp hV).differentiable (by simp) p).hasFDerivAt) hi.integrableOn
  simp_rw [hb1,hb2,hb3,hb4] at ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := divergence V) (fun p hp => by
    unfold divergence; rw [hz1 p hp,hz2 p hp]; simp)]
  simpa only [B,divergence,intervalIntegral.integral_zero,sub_zero,add_zero] using ht

/-- Planar integration by parts for arbitrary C1 fields and actual compact C1 scalar tests. -/
theorem planar_ibp (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) :
    (∫ p, φ p*divergence V p) = -(∫ p, directional φ V p) := by
  have ht := compact_divergence_integral (fun p => φ p • V p) (hφ.smul hV) hc.mul_right hc.mul_right
  simp_rw [divergence_smul φ hφ V hV] at ht
  have hi : Integrable (fun p => φ p*divergence V p) (volume : Measure Plane) := (hφ.continuous.mul (divergence_continuous V hV)).integrable_of_hasCompactSupport hc.mul_right
  have hj : Integrable (directional φ V) (volume : Measure Plane) := (directional_continuous φ hφ V hV.continuous).integrable_of_hasCompactSupport (directional_compact φ hc V)
  rw [integral_add hi hj] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem weightedDivergence_expansion (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (p : Plane) (hp : ρ p ≠ 0) :
    weightedDivergence ρ V p = divergence V p+directional ρ V p/ρ p := by
  rw [weightedDivergence,divergence_smul ρ hρ V hV]
  field_simp

theorem weightedDivergence_continuous (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hpos : ∀ p, ρ p ≠ 0) :
    Continuous (weightedDivergence ρ V) :=
  (divergence_continuous _ (hρ.smul hV)).div hρ.continuous hpos

theorem weighted_integral (ρ : Plane → ℝ) (hρ : Continuous ρ) (hpos : ∀ p, 0 ≤ ρ p)
    (f : Plane → ℝ) : (∫ p, f p ∂weightedArea ρ) = ∫ p, ρ p*f p := by
  unfold weightedArea
  have ht := integral_withDensity_eq_integral_toReal_smul
    (hρ.measurable.ennreal_ofReal) (ae_of_all volume (fun p => ENNReal.ofReal_lt_top)) f
  simpa only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul] using ht

/-- Actual density-weighted weak formula, not a supplied divergence correctness premise. -/
theorem weighted_ibp (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ p, 0 < ρ p)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) :
    (∫ p, φ p*weightedDivergence ρ V p ∂weightedArea ρ) =
      -(∫ p, directional φ V p ∂weightedArea ρ) := by
  rw [weighted_integral ρ hρ.continuous (fun p => (hpos p).le),
    weighted_integral ρ hρ.continuous (fun p => (hpos p).le)]
  have ht := planar_ibp φ hφ hc (fun p => ρ p • V p) (hρ.smul hV)
  have he (p : Plane) : ρ p*(φ p*weightedDivergence ρ V p) =
      φ p*divergence (fun p => ρ p • V p) p := by
    unfold weightedDivergence
    field_simp [ne_of_gt (hpos p)]
    <;> ring
  have hd (p : Plane) : ρ p*directional φ V p = directional φ (fun p => ρ p • V p) p := by
    simp [directional,map_smul,smul_eq_mul]
  simp_rw [he,hd]
  exact ht

/-- Actual Bochner transport through a genuine weighted measure-preserving homeomorphism. -/
theorem weighted_comp_integral (ρ σ : Plane → ℝ) (e : Plane ≃ₜ Plane)
    (hm : MeasurePreserving e (weightedArea ρ) (weightedArea σ)) (f : Plane → ℝ)
    (hf : Continuous f) : (∫ p, f (e p) ∂weightedArea ρ) = ∫ p, f p ∂weightedArea σ := by
  have ht := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at ht
  exact ht.symm

/-- Actual chain rule for scalar tests, using the literal forward tangent law. -/
theorem directional_transport (e : Plane ≃ₜ Plane) (he : ContDiff ℝ 1 e)
    (hi : ContDiff ℝ 1 e.symm) (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ)
    (V W : Plane → Plane) (hW : ∀ p, fderiv ℝ e p (W p) = V (e p)) (p : Plane) :
    directional (φ ∘ e.symm) V (e p) = directional φ W p := by
  have hc : ((φ ∘ e.symm) ∘ e : Plane → ℝ) = φ := by
    funext p
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
  have ht := congrArg (fun L : Plane →L[ℝ] ℝ => L (W p))
    (fderiv_comp p ((hφ.comp hi).differentiable (by simp) (e p)) (he.differentiable (by simp) p))
  rw [hc] at ht
  change directional φ W p = fderiv ℝ (φ ∘ e.symm) (e p) (fderiv ℝ e p (W p)) at ht
  rw [hW p] at ht
  exact ht.symm

/-- Weighted divergence covariance first as an actual compact-test integral identity. -/
theorem covariance_pairings (ρ σ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hσ : ContDiff ℝ 1 σ)
    (hρpos : ∀ p, 0 < ρ p) (hσpos : ∀ p, 0 < σ p)
    (e : Plane ≃ₜ Plane) (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm)
    (hm : MeasurePreserving e (weightedArea ρ) (weightedArea σ))
    (V W : Plane → Plane) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hT : ∀ p, fderiv ℝ e p (W p) = V (e p))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p, φ p*weightedDivergence ρ W p ∂weightedArea ρ) =
      ∫ p, φ p*weightedDivergence σ V (e p) ∂weightedArea ρ := by
  let η := φ ∘ e.symm
  have hη : ContDiff ℝ 1 η := hφ.comp hi
  have hcη : HasCompactSupport η := hc.comp_isClosedEmbedding e.symm.isClosedEmbedding
  have ht := weighted_ibp σ hσ hσpos η hη hcη V hV
  have hcomp := weighted_comp_integral ρ σ e hm (fun p => η p*weightedDivergence σ V p)
    (hη.continuous.mul (weightedDivergence_continuous σ hσ V hV (fun p => ne_of_gt (hσpos p))))
  have hd := weighted_comp_integral ρ σ e hm (directional η V) (directional_continuous η hη V hV.continuous)
  have hηe (p : Plane) : η (e p) = φ p := by
    dsimp [η]
    rw [e.symm_apply_apply]
  simp_rw [hηe] at hcomp
  rw [← hcomp,← hd] at ht
  apply (weighted_ibp ρ hρ hρpos φ hφ hc W hW).trans
  simpa only [η,directional_transport e he hi φ hφ V W hT] using ht.symm

/-- The pinned fundamental lemma upgrades actual weak covariance to pointwise covariance. -/
theorem weighted_covariance (ρ σ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hσ : ContDiff ℝ 1 σ)
    (hρpos : ∀ p, 0 < ρ p) (hσpos : ∀ p, 0 < σ p)
    (e : Plane ≃ₜ Plane) (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm)
    (hm : MeasurePreserving e (weightedArea ρ) (weightedArea σ))
    (V W : Plane → Plane) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hT : ∀ p, fderiv ℝ e p (W p) = V (e p)) (p : Plane) :
    weightedDivergence ρ W p = weightedDivergence σ V (e p) := by
  let f : Plane → ℝ := fun p => ρ p*(weightedDivergence ρ W p-weightedDivergence σ V (e p))
  have hD := weightedDivergence_continuous ρ hρ W hW (fun p => ne_of_gt (hρpos p))
  have hE := (weightedDivergence_continuous σ hσ V hV (fun p => ne_of_gt (hσpos p))).comp e.continuous
  have hf : Continuous f := hρ.continuous.mul (hD.sub hE)
  have hzero : ∀ φ : Plane → ℝ, ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞ φ → HasCompactSupport φ →
      (∫ p, φ p • f p) = 0 := by
    intro φ hφ hc
    have hφ' : ContDiff ℝ 1 φ := (contMDiff_iff_contDiff.mp hφ).of_le (by simp)
    have ht := covariance_pairings ρ σ hρ hσ hρpos hσpos e he hi hm V W hV hW hT φ hφ' hc
    rw [weighted_integral ρ hρ.continuous (fun p => (hρpos p).le),
      weighted_integral ρ hρ.continuous (fun p => (hρpos p).le)] at ht
    have hA : Integrable (fun p => ρ p*(φ p*weightedDivergence ρ W p)) (volume : Measure Plane) :=
      (hρ.continuous.mul (hφ'.continuous.mul hD)).integrable_of_hasCompactSupport (hc.mul_right.mul_left)
    have hB : Integrable (fun p => ρ p*(φ p*weightedDivergence σ V (e p))) (volume : Measure Plane) :=
      (hρ.continuous.mul (hφ'.continuous.mul hE)).integrable_of_hasCompactSupport (hc.mul_right.mul_left)
    have hh : (∫ p, φ p • f p) =
        (∫ p, ρ p*(φ p*weightedDivergence ρ W p))-(∫ p, ρ p*(φ p*weightedDivergence σ V (e p))) := by
      rw [← integral_sub hA hB]
      apply integral_congr_ae
      exact ae_of_all _ (fun p => by dsimp [f]; ring)
    rw [hh,ht,sub_self]
  have hae := ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓘(ℝ,Plane))
    (hf.locallyIntegrable (μ := (volume : Measure Plane))) hzero
  have hall : f = 0 := (hf.ae_eq_iff_eq volume continuous_const).mp hae
  have hp : ρ p*(weightedDivergence ρ W p-weightedDivergence σ V (e p)) = 0 := congrFun hall p
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (ne_of_gt (hρpos p)))

/-- Actual Fermi Gram measure is the preceding geometric coordinate area, with positive orientation. -/
theorem fermi_area (ell : ℝ) : weightedArea (fun p => ell*Real.cosh p.1) = ThinPartFermiVolume.area ell := rfl

/-- The literal global cylinder coordinate field is exactly the Gram-density divergence formula. -/
theorem cylinder_divergence (ell : ℝ) [NeZero ell]
    (X : ∀ q : ThinPartFermiQuotient.Space ell, TangentSpace (𝓘(ℝ,Plane)) q)
    (hX : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)).tangent 1
      (fun q => (⟨q,X q⟩ : TangentBundle (𝓘(ℝ,Plane)) (ThinPartFermiQuotient.Space ell)))) (p : Plane) :
    weightedDivergence (fun p => ell*Real.cosh p.1)
      (fun p => ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell p)) p =
      ThinPartFermiWeakTests.divergence ell X (ThinPartFermiTangent.parameter ell p) := by
  rw [ThinPartFermiWeakTests.divergence_lift ell X hX p]
  have h1 : (fun z : Plane => ((ell*Real.cosh z.1) •
      ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell z)).1) =
      fun z => (ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell z)).1*(ell*Real.cosh z.1) := by
    funext z
    change (ell*Real.cosh z.1)*(ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell z)).1 = _
    ring
  have h2 : (fun z : Plane => ((ell*Real.cosh z.1) •
      ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell z)).2) =
      fun z => (ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell z)).2*(ell*Real.cosh z.1) := by
    funext z
    change (ell*Real.cosh z.1)*(ThinPartFermiWeakTests.components ell X (ThinPartFermiTangent.parameter ell z)).2 = _
    ring
  change ((fderiv ℝ (fun z => ((ell*Real.cosh z.1) • ThinPartFermiWeakTests.components ell X
      (ThinPartFermiTangent.parameter ell z)).1) p (1,0))+
    (fderiv ℝ (fun z => ((ell*Real.cosh z.1) • ThinPartFermiWeakTests.components ell X
      (ThinPartFermiTangent.parameter ell z)).2) p (0,1))) / (ell*Real.cosh p.1) = _
  rw [h1,h2]

/-- A nonconstant actual Gram-density model has the expected radial divergence. -/
theorem genuine_fermi_radial (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    weightedDivergence (fun p => ell*Real.cosh p.1) (fun _ => (1,0)) p = Real.tanh p.1 := by
  have hρ : ContDiff ℝ 1 (fun p : Plane => ell*Real.cosh p.1) := by fun_prop
  rw [weightedDivergence_expansion _ hρ _ contDiff_const p (mul_ne_zero hell (ne_of_gt (Real.cosh_pos _)))]
  have hd : HasFDerivAt (fun p : Plane => ell*Real.cosh p.1)
      (ell • (Real.sinh p.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    exact ((Real.hasDerivAt_cosh p.1).comp_hasFDerivAt p (hasFDerivAt_fst)).const_mul ell
  rw [directional,hd.fderiv,divergence]
  simp [Real.tanh_eq_sinh_div_cosh]
  field_simp [hell]

/-- Actual positive continuous densities give locally finite chart-Gram measures. -/
theorem weightedArea_locallyFinite (ρ : Plane → ℝ) (hρ : Continuous ρ) :
    IsLocallyFiniteMeasure (weightedArea ρ) := IsLocallyFiniteMeasure.withDensity_ofReal hρ

theorem weak_integrands_integrable (ρ : Plane → ℝ) (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ p, 0 < ρ p)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) :
    Integrable (fun p => φ p*weightedDivergence ρ V p) (weightedArea ρ) ∧
      Integrable (directional φ V) (weightedArea ρ) := by
  letI := weightedArea_locallyFinite ρ hρ.continuous
  exact ⟨(hφ.continuous.mul (weightedDivergence_continuous ρ hρ V hV (fun p => ne_of_gt (hpos p)))).integrable_of_hasCompactSupport hc.mul_right,
    (directional_continuous φ hφ V hV.continuous).integrable_of_hasCompactSupport (directional_compact φ hc V)⟩

/-- The actual Fermi coordinate rescaling is constructed through the same native hyperbolic point. -/
def fermiScale (ell : ℝ) (hell : ell ≠ 0) : Plane ≃ₜ Plane :=
  (ThinPartFermi.homeomorph ell hell).trans (ThinPartFermi.homeomorph 1 one_ne_zero).symm

theorem fermiScale_apply (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    fermiScale ell hell p = (p.1,ell*p.2) := by
  have hl : ThinPartFermi.lift ell p = ThinPartFermi.lift 1 (p.1,ell*p.2) := by
    apply UpperHalfPlane.coe_injective
    apply Complex.ext
    · simp only [UpperHalfPlane.coe_re,ThinPartFermi.lift_re,ThinPartFermi.x,ThinPartFermi.scale,one_mul]
    · simp only [UpperHalfPlane.coe_im,ThinPartFermi.lift_im,ThinPartFermi.y,ThinPartFermi.scale,one_mul]
  change ThinPartFermi.inverse 1 (ThinPartFermi.lift ell p) = _
  rw [hl,ThinPartFermi.inverse_left 1 one_ne_zero]

theorem fermiScale_inverse (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    (fermiScale ell hell).symm p = (p.1,p.2/ell) := by
  apply (fermiScale ell hell).injective
  rw [Homeomorph.apply_symm_apply,fermiScale_apply]
  ext <;> dsimp <;> field_simp

/-- This actual scale transports the genuine native-volume-derived Fermi areas. -/
theorem fermiScale_measurePreserving (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (fermiScale ell (ne_of_gt hell))
      (weightedArea (fun p => ell*Real.cosh p.1)) (weightedArea (fun p => Real.cosh p.1)) := by
  have hi := MeasurePreserving.symm (ThinPartFermi.homeomorph 1 one_ne_zero).toMeasurableEquiv
    (ThinPartFermiVolume.lift_measurePreserving 1 zero_lt_one)
  have hm := hi.comp (ThinPartFermiVolume.lift_measurePreserving ell hell)
  have ht : ThinPartFermiVolume.area 1 = weightedArea (fun p => Real.cosh p.1) := by
    rw [← fermi_area 1]
    congr 1
    funext p
    rw [one_mul]
  rw [fermi_area,← ht]
  exact hm

/-- Nonzero weighted Euler data at the actual coordinate origin. -/
theorem genuine_euler :
    weightedDivergence (fun p : Plane => Real.cosh p.1) (fun p => p) (0,0) = 2 := by
  have ht := weightedDivergence_expansion (fun p : Plane => Real.cosh p.1) (by fun_prop)
    (fun p : Plane => p) (by fun_prop) (0,0) (by simp)
  have h1 : HasFDerivAt (fun z : Plane => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,0) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : Plane => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,0) := hasFDerivAt_snd
  norm_num [divergence,directional,h1.fderiv,h2.fderiv] at ht
  exact ht

theorem fermiScale_C1 (ell : ℝ) (hell : ell ≠ 0) : ContDiff ℝ 1 (fermiScale ell hell) := by
  have he : (fermiScale ell hell : Plane → Plane) = fun p => (p.1,ell*p.2) := funext (fermiScale_apply ell hell)
  rw [he]
  fun_prop

theorem fermiScale_inverse_C1 (ell : ℝ) (hell : ell ≠ 0) : ContDiff ℝ 1 (fermiScale ell hell).symm := by
  have he : ((fermiScale ell hell).symm : Plane → Plane) = fun p => (p.1,p.2/ell) := funext (fermiScale_inverse ell hell)
  rw [he]
  fun_prop

def scaledPullback (ell : ℝ) (hell : ell ≠ 0) (V : Plane → Plane) (p : Plane) : Plane :=
  ((V (fermiScale ell hell p)).1,(V (fermiScale ell hell p)).2/ell)

theorem scaledPullback_C1 (ell : ℝ) (hell : ell ≠ 0) (V : Plane → Plane) (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (scaledPullback ell hell V) := by
  have he := fermiScale_C1 ell hell
  unfold scaledPullback
  fun_prop

theorem scaledPullback_forward (ell : ℝ) (hell : ell ≠ 0) (V : Plane → Plane) (p : Plane) :
    fderiv ℝ (fermiScale ell hell) p (scaledPullback ell hell V p) = V (fermiScale ell hell p) := by
  have he : (fermiScale ell hell : Plane → Plane) = fun p => (p.1,ell*p.2) := funext (fermiScale_apply ell hell)
  have hd : HasFDerivAt (fun p : Plane => (p.1,ell*p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ell • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul ell)
  conv_lhs => rw [he,hd.fderiv]
  ext <;> simp [scaledPullback] <;> field_simp [hell]

/-- Genuine geometric scale covariance with its native-volume law fully discharged. -/
theorem fermiScale_covariance (ell : ℝ) (hell : 0 < ell) (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (p : Plane) :
    weightedDivergence (fun p => ell*Real.cosh p.1) (scaledPullback ell (ne_of_gt hell) V) p =
      weightedDivergence (fun p => Real.cosh p.1) V (fermiScale ell (ne_of_gt hell) p) := by
  exact weighted_covariance _ _ (by fun_prop) (by fun_prop)
    (fun p => mul_pos hell (Real.cosh_pos _)) (fun p => Real.cosh_pos _)
    (fermiScale ell (ne_of_gt hell)) (fermiScale_C1 ell _) (fermiScale_inverse_C1 ell _)
    (fermiScale_measurePreserving ell hell) V (scaledPullback ell (ne_of_gt hell) V)
    hV (scaledPullback_C1 ell _ V hV) (scaledPullback_forward ell _ V) p

end Bolza.ThinPartWeightedDivergence

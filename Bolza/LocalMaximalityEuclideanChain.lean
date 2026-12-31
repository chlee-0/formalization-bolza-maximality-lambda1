/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityL2Chain
public import Bolza.ThinPartEuclideanApproximation
public import Mathlib.Analysis.Calculus.MeanValue
public import Bolza.ThinPartWeightedDivergence
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityEuclideanChain
open Topology MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Convolution
open ThinPartFermi ThinPartEuclideanSmoothing ThinPartEuclideanApproximation
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

/-- Smooth bounded-derivative composition of a genuine full-plane weak directional derivative.
Both compact-test integrability terms are derived. -/
theorem smooth_chain (f g : L2) (v : Plane)
    (hw : ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x,f x*fderiv ℝ ψ x v)=-(∫ x,g x*ψ x))
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0=0)
    (C : NNReal) (hC : ∀ t,‖deriv F t‖₊≤C) :
    MemLp (fun x => F (f x)) 2 volume ∧
    MemLp (fun x => deriv F (f x)*g x) 2 volume ∧
    ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      Integrable (fun x => F (f x)*fderiv ℝ ψ x v) volume ∧
      Integrable (fun x => deriv F (f x)*g x*ψ x) volume ∧
      (∫ x,F (f x)*fderiv ℝ ψ x v)=-(∫ x,deriv F (f x)*g x*ψ x) := by
  have hLip : LipschitzWith C F := lipschitzWith_of_nnNorm_deriv_le
    (hF.differentiable one_ne_zero) hC
  have hc (t : ℝ) : ‖deriv F t‖≤(C : ℝ) := by exact_mod_cast hC t
  have hcoeff : AEStronglyMeasurable (fun x => deriv F (f x)) volume :=
    (hF.continuous_deriv_one.measurable.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
  have hm : MemLp (fun x => deriv F (f x)) ∞ volume :=
    memLp_top_of_bound hcoeff C (Eventually.of_forall (fun x => hc _))
  have hval : MemLp (fun x => F (f x)) 2 volume := hLip.comp_memLp hF0 (Lp.memLp f)
  refine ⟨hval,hm.fun_mul (Lp.memLp g),?_⟩
  intro ψ hψ hcψ
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ2 := (ThinPartEuclideanH1.compact_euclidean ψ hψ.continuous hcψ).1
  have hdψ2 := (ThinPartEuclideanH1.compact_euclidean _ hdψ (hcψ.fderiv_apply ℝ v)).1
  have hi1 := hval.integrable_mul hdψ2
  have hi2 : Integrable (fun x => deriv F (f x)*g x*ψ x) volume :=
    (show MemLp (fun x => deriv F (f x)*g x) 2 volume from hm.fun_mul (Lp.memLp g)).integrable_mul hψ2
  refine ⟨hi1,hi2,?_⟩
  let ψL : L2 := hψ2.toLp ψ
  let dψL : L2 := hdψ2.toLp (fun x => fderiv ℝ ψ x v)
  let fn (n : ℕ) : Plane → ℝ := (f ⋆[M,volume] (ThinPartLocalRigidity.bump n).normed volume)
  let gn (n : ℕ) : Plane → ℝ := (g ⋆[M,volume] (ThinPartLocalRigidity.bump n).normed volume)
  have hs (n : ℕ) : ContDiff ℝ 1 (fn n) := (mollify_contDiff n f).of_le (by simp)
  have hcomp (n : ℕ) : ContDiff ℝ 1 (fun x => F (fn n x)) := hF.comp (hs n)
  have hd (n : ℕ) (x : Plane) : fderiv ℝ (fun x => F (fn n x)) x v=
      deriv F (fn n x)*gn n x := by
    have he := ((hF.differentiable one_ne_zero (fn n x)).hasDerivAt.comp_hasFDerivAt x
      ((hs n).differentiable one_ne_zero x).hasFDerivAt).fderiv
    have he' := congrArg (fun A : Plane →L[ℝ] ℝ => A v) he
    have hh := convolution_weak_derivative f g v ((ThinPartLocalRigidity.bump n).normed volume)
      ((ThinPartLocalRigidity.bump n).contDiff_normed) (ThinPartLocalRigidity.bump n).hasCompactSupport_normed hw x
    change fderiv ℝ (fn n) x v=gn n x at hh
    simpa only [Function.comp_def,IsSMulApply.smul_apply,smul_eq_mul,hh] using he'
  have hweak (n : ℕ) : (∫ x,F (fn n x)*fderiv ℝ ψ x v)=
      -(∫ x,deriv F (fn n x)*gn n x*ψ x) := by
    have hi := ThinPartWeightedDivergence.planar_ibp ψ hψ hcψ
      (fun x => F (fn n x) • v) ((hcomp n).smul contDiff_const)
    have hdiv (x : Plane) : ThinPartWeightedDivergence.divergence (fun x => F (fn n x) • v) x=
        fderiv ℝ (fun x => F (fn n x)) x v := by
      rw [ThinPartWeightedDivergence.divergence_smul _ (hcomp n) _ contDiff_const]
      simp [ThinPartWeightedDivergence.divergence,ThinPartWeightedDivergence.directional]
    have hdir (x : Plane) : ThinPartWeightedDivergence.directional ψ (fun x => F (fn n x) • v) x=
        F (fn n x)*fderiv ℝ ψ x v := by
      simp [ThinPartWeightedDivergence.directional,map_smul]
    simp_rw [hdiv,hdir] at hi
    have he : (∫ x,ψ x*fderiv ℝ (fun x => F (fn n x)) x v)=
        ∫ x,deriv F (fn n x)*gn n x*ψ x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hd]
      ring
    rw [he] at hi
    linarith
  have hvs : Tendsto (fun n => hLip.compLp hF0 (mollify n f)) atTop
      (𝓝 (hLip.compLp hF0 f)) :=
    (hLip.continuous_compLp hF0).continuousAt.tendsto.comp (mollify_tendsto f)
  have hl : Tendsto (fun n => ∫ x,F (fn n x)*fderiv ℝ ψ x v) atTop
      (𝓝 (∫ x,F (f x)*fderiv ℝ ψ x v)) := by
    have hint (q : L2) (u : Plane → ℝ) (hu : q =ᵐ[volume] u) :
        inner ℝ q dψL=∫ x,u x*fderiv ℝ ψ x v := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu,hdψ2.coeFn_toLp] with x hx hz
      change dψL x=fderiv ℝ ψ x v at hz
      simp only [Real.inner_apply,hx,hz]
    have hseq (n : ℕ) : inner ℝ (hLip.compLp hF0 (mollify n f)) dψL=
        ∫ x,F (fn n x)*fderiv ℝ ψ x v := by
      apply hint
      filter_upwards [hLip.coeFn_compLp hF0 (mollify n f),mollify_ae n f] with x hx hy
      simpa only [Function.comp_apply,hy] using hx
    have hlim := hint _ _ (hLip.coeFn_compLp hF0 f)
    have hh : Tendsto (fun n => inner ℝ (hLip.compLp hF0 (mollify n f)) dψL) atTop
        (𝓝 (inner ℝ (hLip.compLp hF0 f) dψL)) := hvs.inner tendsto_const_nhds
    simpa only [hseq,hlim,Function.comp_apply] using hh
  have hr : Tendsto (fun n => ∫ x,deriv F (fn n x)*gn n x*ψ x) atTop
      (𝓝 (∫ x,deriv F (f x)*g x*ψ x)) := by
    have ha (n : ℕ) : AEStronglyMeasurable (fun x => deriv F (mollify n f x)) volume :=
      (hF.continuous_deriv_one.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ x,‖deriv F (mollify n f x)‖≤(C : ℝ) := Eventually.of_forall (fun x => hc _)
    have ht : ∀ᵐ x,Tendsto (fun n => deriv F (mollify n f x)) atTop (𝓝 (deriv F (f x))) := by
      filter_upwards [mollify_tendsto_ae f] with x hx
      exact hF.continuous_deriv_one.continuousAt.tendsto.comp hx
    have hh := LocalMaximalityL2Chain.weighted_pair_tendsto (fun n => mollify n g) g ψL
      (mollify_tendsto g) _ (fun x => deriv F (f x)) C ha hb ht
    have hseq (n : ℕ) : (∫ x,deriv F (mollify n f x)*mollify n g x*ψL x)=
        ∫ x,deriv F (fn n x)*gn n x*ψ x := by
      apply integral_congr_ae
      filter_upwards [mollify_ae n f,mollify_ae n g,hψ2.coeFn_toLp] with x hx hy hz
      change ψL x=ψ x at hz
      rw [hx,hy,hz]
    have hlim : (∫ x,deriv F (f x)*g x*ψL x)=∫ x,deriv F (f x)*g x*ψ x := by
      apply integral_congr_ae
      filter_upwards [hψ2.coeFn_toLp] with x hx
      change ψL x=ψ x at hx
      rw [hx]
    simpa only [hseq,hlim,Function.comp_apply] using hh
  have heq : (fun n => ∫ x,F (fn n x)*fderiv ℝ ψ x v)=
      (fun n => -(∫ x,deriv F (fn n x)*gn n x*ψ x)) := funext hweak
  have hrn := hr.neg
  rw [← heq] at hrn
  exact tendsto_nhds_unique hl hrn
end Bolza.LocalMaximalityEuclideanChain

run_cmd do
  for n in [``Bolza.LocalMaximalityEuclideanChain.smooth_chain] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

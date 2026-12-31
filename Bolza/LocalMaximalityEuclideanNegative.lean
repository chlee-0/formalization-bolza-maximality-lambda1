/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityEuclideanChain
public import Bolza.LocalMaximalityNegativeApprox
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityEuclideanNegative
open Topology MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff
open ThinPartFermi ThinPartEuclideanSmoothing ThinPartEuclideanApproximation
open LocalMaximalityNegativeApprox

/-- The negative part of a genuine Euclidean weak derivative, including the zero-level branch. -/
theorem negative_chain (f g : L2) (v : Plane)
    (hw : ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x,f x*fderiv ℝ ψ x v)=-(∫ x,g x*ψ x)) :
    MemLp (fun x => min (f x) 0) 2 volume ∧
    MemLp (fun x => if f x<0 then g x else 0) 2 volume ∧
    ∀ ψ : Plane → ℝ,ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      Integrable (fun x => min (f x) 0*fderiv ℝ ψ x v) volume ∧
      Integrable (fun x => (if f x<0 then g x else 0)*ψ x) volume ∧
      (∫ x,min (f x) 0*fderiv ℝ ψ x v)=-(∫ x,(if f x<0 then g x else 0)*ψ x) := by
  obtain ⟨C,hC⟩ := profile_bound
  have hd (n : ℕ) (t : ℝ) : ‖deriv (trunc n) t‖₊≤C := by
    rw [trunc_deriv]
    exact_mod_cast hC _
  have hc (n : ℕ) := LocalMaximalityEuclideanChain.smooth_chain f g v hw (trunc n)
    (trunc_C1 n) (trunc_zero n) C (hd n)
  have hm : MemLp (fun x => min (f x) 0) 2 volume :=
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const 0).comp_memLp (by simp) (Lp.memLp f)
  let U (n : ℕ) : L2 := (hc n).1.toLp (fun x => trunc n (f x))
  let N : L2 := hm.toLp (fun x => min (f x) 0)
  have hU : Tendsto U atTop (𝓝 N) := by
    apply strong_of_ae_contraction
    · intro n
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(hc n).1.coeFn_toLp,hm.coeFn_toLp] with x hx hy
      change U n x=trunc n (f x) at hx
      change N x=min (f x) 0 at hy
      rw [hx,hy]
      exact trunc_domination n (f x)
    · have ha := ae_all_iff.mpr (fun n => (hc n).1.coeFn_toLp)
      filter_upwards [ha,hm.coeFn_toLp] with x hx hy
      change N x=min (f x) 0 at hy
      rw [hy]
      have he (n : ℕ) : U n x=trunc n (f x) := hx n
      simp_rw [he]
      exact trunc_tendsto (f x)
  let a (n : ℕ) (x : Plane) := deriv (trunc n) (f x)
  let a0 (x : Plane) : ℝ := if f x<0 then 1 else 0
  have ha (n : ℕ) : AEStronglyMeasurable (a n) volume :=
    ((trunc_C1 n).continuous_deriv_one.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x,‖a n x‖≤(C : ℝ) := by
    filter_upwards with x
    exact_mod_cast hd n (f x)
  have ht : ∀ᵐ x,Tendsto (fun n => a n x) atTop (𝓝 (a0 x)) :=
    Eventually.of_forall (fun x => derivative_tendsto (f x))
  have hma : AEStronglyMeasurable a0 volume := aestronglyMeasurable_of_tendsto_ae atTop ha ht
  have hm0 : MemLp a0 ∞ volume := memLp_top_of_bound hma 1
    (Eventually.of_forall (fun x => by dsimp [a0]; split_ifs <;> norm_num))
  have hn : MemLp (fun x => if f x<0 then g x else 0) 2 volume := by
    have hh : MemLp (fun x => a0 x*g x) 2 volume := hm0.fun_mul (Lp.memLp g)
    simpa only [a0,ite_mul,one_mul,zero_mul] using hh
  refine ⟨hm,hn,?_⟩
  intro ψ hψ hcψ
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ2 := (ThinPartEuclideanH1.compact_euclidean ψ hψ.continuous hcψ).1
  have hdψ2 := (ThinPartEuclideanH1.compact_euclidean _ hdψ (hcψ.fderiv_apply ℝ v)).1
  refine ⟨hm.integrable_mul hdψ2,hn.integrable_mul hψ2,?_⟩
  have hl : Tendsto (fun n => ∫ x,trunc n (f x)*fderiv ℝ ψ x v) atTop
      (𝓝 (∫ x,min (f x) 0*fderiv ℝ ψ x v)) := by
    have hh := LocalMaximalityL2Chain.pair_tendsto U N hU _ hdψ2
    have he (n : ℕ) : (∫ x,U n x*fderiv ℝ ψ x v)=∫ x,trunc n (f x)*fderiv ℝ ψ x v := by
      apply integral_congr_ae
      filter_upwards [(hc n).1.coeFn_toLp] with x hx
      change U n x=trunc n (f x) at hx
      rw [hx]
    have he0 : (∫ x,N x*fderiv ℝ ψ x v)=∫ x,min (f x) 0*fderiv ℝ ψ x v := by
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      change N x=min (f x) 0 at hx
      rw [hx]
    simpa only [he,he0] using hh
  let ψL : L2 := hψ2.toLp ψ
  have hr : Tendsto (fun n => ∫ x,deriv (trunc n) (f x)*g x*ψ x) atTop
      (𝓝 (∫ x,(if f x<0 then g x else 0)*ψ x)) := by
    have hh := LocalMaximalityL2Chain.weighted_pair_tendsto (fun _ => g) g ψL
      tendsto_const_nhds a a0 C ha hb ht
    have he (n : ℕ) : (∫ x,a n x*g x*ψL x)=∫ x,deriv (trunc n) (f x)*g x*ψ x := by
      apply integral_congr_ae
      filter_upwards [hψ2.coeFn_toLp] with x hx
      change ψL x=ψ x at hx
      rw [hx]
    have he0 : (∫ x,a0 x*g x*ψL x)=∫ x,(if f x<0 then g x else 0)*ψ x := by
      apply integral_congr_ae
      filter_upwards [hψ2.coeFn_toLp] with x hx
      change ψL x=ψ x at hx
      rw [hx]
      dsimp [a0]
      split_ifs <;> simp
    simpa only [he,he0] using hh
  have heq : (fun n => ∫ x,trunc n (f x)*fderiv ℝ ψ x v)=
      (fun n => -(∫ x,deriv (trunc n) (f x)*g x*ψ x)) :=
    funext (fun n => ((hc n).2.2 ψ hψ hcψ).2.2)
  have hrn := hr.neg
  rw [← heq] at hrn
  exact tendsto_nhds_unique hl hrn
end Bolza.LocalMaximalityEuclideanNegative

run_cmd do
  for n in [``Bolza.LocalMaximalityEuclideanNegative.negative_chain] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

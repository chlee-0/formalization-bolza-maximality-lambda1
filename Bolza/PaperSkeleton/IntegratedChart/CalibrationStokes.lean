/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import RiemannDynamics.Analysis.WeakLimits.JacobianWeakContinuity.NullLagrangian
import Bolza.PaperSkeleton.IntegratedChart.RationalCalibration
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Stokes' theorem for the one-form `Re (L(x, G x) dG + M(x, G x) dx)`, where `G` is continuous, absolutely continuous on lines and has partial
derivatives in `L²` locally. The tool is the null-Lagrangian identity of the provider. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes

open MeasureTheory Complex RiemannDynamics Topology RationalCalibration
open scoped ContDiff ENNReal NNReal Manifold

/-- A continuous map that is differentiable almost everywhere and absolutely continuous on lines, with partial derivatives `fx`, `fy` in `L²` locally. -/
structure Sob (f fx fy : ℂ → ℂ) : Prop where
  cont : Continuous f
  diff : ∀ᵐ z, DifferentiableAt ℝ f z
  hor : ACLHorizontal f fx
  ver : ACLVertical f fy
  memx : MemLpLocOn fx 2 Set.univ
  memy : MemLpLocOn fy 2 Set.univ

theorem finite_restrict {K : Set ℂ} (hK : IsCompact K) : IsFiniteMeasure (volume.restrict K) :=
  ⟨by simpa using hK.measure_lt_top⟩

theorem locInt {g : ℂ → ℂ} (h : MemLpLocOn g 2 Set.univ) : LocallyIntegrable g := by
  rw [locallyIntegrable_iff]; intro K hK
  have := finite_restrict hK
  exact (h K (Set.subset_univ _) hK).integrable one_le_two

theorem locInt_mul {g h : ℂ → ℂ} (hg : MemLpLocOn g 2 Set.univ) (hh : MemLpLocOn h 2 Set.univ) : LocallyIntegrable (fun z => g z * h z) := by
  rw [locallyIntegrable_iff]; intro K hK
  exact (hg K (Set.subset_univ _) hK).integrable_mul (hh K (Set.subset_univ _) hK)

theorem memLpLocOn_of_continuous {g : ℂ → ℂ} (h : Continuous g) : MemLpLocOn g 2 Set.univ := by
  intro K _ hK
  have := finite_restrict hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable C ((ae_restrict_iff' hK.measurableSet).2 (.of_forall hC))

namespace Sob
variable {f fx fy g gx gy : ℂ → ℂ}

theorem id : Sob (fun z => z) (fun _ => 1) (fun _ => I) where
  cont := continuous_id
  diff := .of_forall fun _ => differentiableAt_id
  hor := by
    refine .of_forall fun y => ⟨fun a b => ?_, .of_forall fun x => ?_⟩
    · have h : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ) + y * I) := ofRealCLM.contDiff.add contDiff_const
      refine h.contDiffOn.absolutelyContinuousOnInterval.congr fun x _ => ?_
      apply Complex.ext <;> simp
    · have h := (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
      apply Complex.ext <;> simp
  ver := by
    refine .of_forall fun x => ⟨fun a b => ?_, .of_forall fun y => ?_⟩
    · have h : ContDiff ℝ 1 (fun y : ℝ => (x : ℂ) + y * I) := contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
      refine h.contDiffOn.absolutelyContinuousOnInterval.congr fun y _ => ?_
      apply Complex.ext <;> simp
    · have h := ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
      refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
      apply Complex.ext <;> simp
  memx := memLpLocOn_of_continuous continuous_const
  memy := memLpLocOn_of_continuous continuous_const

theorem pair_ac {u v : ℝ → ℂ} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => (u t, v t)) a b := by
  refine (((ContinuousLinearMap.inl ℝ ℂ ℂ).lipschitzWith.comp_absolutelyContinuousOnInterval hu).add
    ((ContinuousLinearMap.inr ℝ ℂ ℂ).lipschitzWith.comp_absolutelyContinuousOnInterval hv)).congr fun t _ => ?_
  simp

theorem mem_comp {F : ℂ × ℂ → ℂ} {K : ℝ≥0} (hF : ContDiff ℝ 1 F) (hK : LipschitzWith K F) (hf : Continuous f) (hg : Continuous g)
    (h1 : MemLpLocOn fx 2 Set.univ) (h2 : MemLpLocOn gx 2 Set.univ) :
    MemLpLocOn (fun z => fderiv ℝ F (f z, g z) (fx z, gx z)) 2 Set.univ := by
  intro S hS hSc
  have a := h1 S hS hSc
  have b := h2 S hS hSc
  have hm : AEStronglyMeasurable (fun z => fderiv ℝ F (f z, g z) (fx z, gx z)) (volume.restrict S) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hF.continuous_fderiv one_ne_zero).comp (hf.prodMk hg)).aestronglyMeasurable.prodMk (a.aestronglyMeasurable.prodMk b.aestronglyMeasurable))
  refine (a.norm.add b.norm).of_le_mul (c := K) hm (.of_forall fun z => ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hK) ?_ (norm_nonneg _) K.2)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), Prod.norm_def]
  exact max_le (by simp) (by simp)

/-- The class is closed under `C¹` functions of two maps with a bounded derivative. -/
theorem comp {F : ℂ × ℂ → ℂ} {K : ℝ≥0} (hF : ContDiff ℝ 1 F) (hK : LipschitzWith K F) (hf : Sob f fx fy) (hg : Sob g gx gy) :
    Sob (fun z => F (f z, g z)) (fun z => fderiv ℝ F (f z, g z) (fx z, gx z)) (fun z => fderiv ℝ F (f z, g z) (fy z, gy z)) where
  cont := hF.continuous.comp (hf.cont.prodMk hg.cont)
  diff := by
    filter_upwards [hf.diff, hg.diff] with z a b
    exact ((hF.differentiable one_ne_zero).differentiableAt).comp z (a.prodMk b)
  hor := by
    filter_upwards [hf.hor, hg.hor] with y h1 h2
    refine ⟨fun a b => hK.comp_absolutelyContinuousOnInterval (pair_ac (h1.1 a b) (h2.1 a b)), ?_⟩
    filter_upwards [h1.2, h2.2] with x a b
    exact ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt x (a.prodMk b)
  ver := by
    filter_upwards [hf.ver, hg.ver] with x h1 h2
    refine ⟨fun a b => hK.comp_absolutelyContinuousOnInterval (pair_ac (h1.1 a b) (h2.1 a b)), ?_⟩
    filter_upwards [h1.2, h2.2] with y a b
    exact ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt y (a.prodMk b)
  memx := mem_comp hF hK hf.cont hg.cont hf.memx hg.memx
  memy := mem_comp hF hK hf.cont hg.cont hf.memy hg.memy

theorem lin (T : ℂ × ℂ →L[ℝ] ℂ) (hf : Sob f fx fy) (hg : Sob g gx gy) :
    Sob (fun z => T (f z, g z)) (fun z => T (fx z, gx z)) (fun z => T (fy z, gy z)) := by
  simpa using comp T.contDiff T.lipschitzWith hf hg

variable {η : ℂ → ℝ}

theorem jacobian (hf : Sob f fx fy) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∫ z, jacobianWeak fx fy z * η z = ∫ z, (f z).re * ((fx z).im * fderiv ℝ η z I - (fy z).im * fderiv ℝ η z 1) :=
  integral_jacobianWeak_smul_eq hf.cont hf.diff
    (memWklocP_one_of_acl (memLpLocOn_of_continuous hf.cont) hf.memx hf.memy hf.cont.locallyIntegrable (locInt hf.memx) (locInt hf.memy) hf.hor hf.ver)
    (hasWeakGradient_of_acl hf.cont.locallyIntegrable (locInt hf.memx) (locInt hf.memy) hf.hor hf.ver) hf.memx hf.memy hη hc

theorem int_left (hf : Sob f fx fy) (hg : Sob g gx gy) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    Integrable (fun z => (fx z * gy z - fy z * gx z).re * η z) := by
  have h := ((locInt_mul hf.memx hg.memy).sub (locInt_mul hf.memy hg.memx)).integrable_smul_left_of_hasCompactSupport hη.continuous hc
  refine (reCLM.integrable_comp h).congr (.of_forall fun z => ?_)
  simp; ring

theorem int_right (hf : Sob f fx fy) (hg : Sob g gx gy) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    Integrable (fun z => (f z * gx z).re * fderiv ℝ η z I - (f z * gy z).re * fderiv ℝ η z 1) := by
  have k (v : ℂ) : Continuous (fun z => fderiv ℝ η z v) := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have c (v : ℂ) : HasCompactSupport (fun z => fderiv ℝ η z v) := hc.fderiv_apply (𝕜 := ℝ) v
  have h1 := (locInt_mul (memLpLocOn_of_continuous hf.cont) hg.memx).integrable_smul_left_of_hasCompactSupport (k I) (c I)
  have h2 := (locInt_mul (memLpLocOn_of_continuous hf.cont) hg.memy).integrable_smul_left_of_hasCompactSupport (k 1) (c 1)
  refine (reCLM.integrable_comp (h1.sub h2)).congr (.of_forall fun z => ?_)
  simp; ring

/-- `∫ η Re (df ∧ dg) = ∫ Re (f dg) ∧ dη`. -/
theorem stokes_pair (hf : Sob f fx fy) (hg : Sob g gx gy) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∫ z, (fx z * gy z - fy z * gx z).re * η z = ∫ z, ((f z * gx z).re * fderiv ℝ η z I - (f z * gy z).re * fderiv ℝ η z 1) := by
  let R : ℂ × ℂ →L[ℝ] ℝ := reCLM.comp (.fst ℝ ℂ ℂ)
  let J : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.fst ℝ ℂ ℂ)
  let R' : ℂ × ℂ →L[ℝ] ℝ := reCLM.comp (.snd ℝ ℂ ℂ)
  let J' : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.snd ℝ ℂ ℂ)
  let T1 : ℂ × ℂ →L[ℝ] ℂ := ofRealCLM.comp R + I • ofRealCLM.comp R'
  let T2 : ℂ × ℂ →L[ℝ] ℂ := -ofRealCLM.comp J + I • ofRealCLM.comp J'
  have r1 := lin (ofRealCLM.comp R) hf hg
  have r2 := lin (ofRealCLM.comp R') hf hg
  have m1 := lin (-ofRealCLM.comp J) hf hg
  have m2 := lin (ofRealCLM.comp J') hf hg
  have j1 := jacobian (lin T1 hf hg) hη hc
  have j2 := jacobian (lin T2 hf hg) hη hc
  have e1 : ∫ z, (fx z * gy z - fy z * gx z).re * η z = (∫ z, jacobianWeak (fun z => T1 (fx z, gx z)) (fun z => T1 (fy z, gy z)) z * η z)
      + ∫ z, jacobianWeak (fun z => T2 (fx z, gx z)) (fun z => T2 (fy z, gy z)) z * η z := by
    rw [← integral_add]
    · refine integral_congr_ae (.of_forall fun z => ?_)
      simp [jacobianWeak, T1, T2, R, J, R', J']; ring
    · refine (int_left r1 r2 hη hc).congr (.of_forall fun z => ?_)
      simp [jacobianWeak, T1, R, R']
    · refine (int_left m1 m2 hη hc).congr (.of_forall fun z => ?_)
      simp [jacobianWeak, T2, J, J']
  rw [e1, j1, j2, ← integral_add]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp [T1, T2, R, J, R', J']; ring
  · refine (int_right r1 r2 hη hc).congr (.of_forall fun z => ?_)
    simp [T1, R, R']; ring
  · refine (int_right m1 m2 hη hc).congr (.of_forall fun z => ?_)
    simp [T2, J, J']; ring

end Sob

/-! ### The pulled-back form -/

section Form
variable {G A B : ℂ → ℂ} {η : ℂ → ℝ} {L M : ℂ × ℂ → ℂ}

/-- The two components of `Re (L(x, G x) dG + M(x, G x) dx)`. -/
def compX (L M : ℂ × ℂ → ℂ) (G A B : ℂ → ℂ) (z : ℂ) : ℝ := (L (z, G z) * (A z + B z) + M (z, G z) * 1).re
def compY (L M : ℂ × ℂ → ℂ) (G A B : ℂ → ℂ) (z : ℂ) : ℝ := (L (z, G z) * (I * (A z - B z)) + M (z, G z) * I).re

/-- Stokes' theorem for coefficients that are `C¹` with compact support. -/
theorem stokes_compact (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z))) (hL : ContDiff ℝ 1 L) (hM : ContDiff ℝ 1 M)
    (hLc : HasCompactSupport L) (hMc : HasCompactSupport M) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    Integrable (fun z => curl (fderiv ℝ L (z, G z)) (fderiv ℝ M (z, G z)) (A z) (B z) * η z) ∧
      ∫ z, curl (fderiv ℝ L (z, G z)) (fderiv ℝ M (z, G z)) (A z) (B z) * η z
        = ∫ z, (compX L M G A B z * fderiv ℝ η z I - compY L M G A B z * fderiv ℝ η z 1) := by
  obtain ⟨K, hK⟩ := hL.lipschitzWith_of_hasCompactSupport hLc one_ne_zero
  obtain ⟨K', hK'⟩ := hM.lipschitzWith_of_hasCompactSupport hMc one_ne_zero
  have u := Sob.comp hL hK Sob.id hG
  have v := Sob.comp hM hK' Sob.id hG
  have s1 := Sob.stokes_pair u hG hη hc
  have s2 := Sob.stokes_pair v Sob.id hη hc
  have a1 := Sob.int_left u hG hη hc
  have a2 := Sob.int_left v Sob.id hη hc
  have e (z : ℂ) : curl (fderiv ℝ L (z, G z)) (fderiv ℝ M (z, G z)) (A z) (B z) * η z =
      (fderiv ℝ L (z, G z) (1, A z + B z) * (I * (A z - B z)) - fderiv ℝ L (z, G z) (I, I * (A z - B z)) * (A z + B z)).re * η z
        + (fderiv ℝ M (z, G z) (1, A z + B z) * I - fderiv ℝ M (z, G z) (I, I * (A z - B z)) * 1).re * η z := by
    rw [curl, add_re]; ring
  simp only [e]
  refine ⟨a1.add a2, ?_⟩
  rw [integral_add a1 a2, s1, s2, ← integral_add (Sob.int_right u hG hη hc) (Sob.int_right v Sob.id hη hc)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [compX, compY, add_re]; ring

theorem exists_cutoff {K U : Set (ℂ × ℂ)} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ ρ : ℂ × ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧ ∀ᶠ w in 𝓝ˢ K, ρ w = 1 := by
  obtain ⟨S, hS, hKS, hSU⟩ := exists_compact_between hK hU h
  obtain ⟨ρ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ × ℂ) hK.isClosed hKS
  have hs : tsupport ρ ⊆ S := closure_minimal (fun w hw => by_contra fun hn => hw (h0 w hn)) hS.isClosed
  exact ⟨ρ, ρ.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact hS (subset_closure.trans hs), hs.trans hSU, h1⟩

/-- **Stokes' theorem on an open set of pairs.** `L` and `M` are `C¹` on an open set `U` that contains `(x, G x)` for each `x` in the
support of the test function. No regularity of `G` beyond `Sob` is necessary. -/
theorem stokes {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z)))
    (hL : ContDiffOn ℝ 1 L U) (hM : ContDiffOn ℝ 1 M U) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hη' : ∀ z ∈ tsupport η, (z, G z) ∈ U) :
    Integrable (fun z => curl (fderiv ℝ L (z, G z)) (fderiv ℝ M (z, G z)) (A z) (B z) * η z) ∧
      ∫ z, curl (fderiv ℝ L (z, G z)) (fderiv ℝ M (z, G z)) (A z) (B z) * η z
        = ∫ z, (compX L M G A B z * fderiv ℝ η z I - compY L M G A B z * fderiv ℝ η z 1) := by
  have hK : IsCompact ((fun z => (z, G z)) '' tsupport η) := hc.image (continuous_id.prodMk hG.cont)
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_cutoff hK hU (by rintro _ ⟨z, hz, rfl⟩; exact hη' z hz)
  have cd {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ 1 F U) : ContDiff ℝ 1 (fun w => ρ w • F w) := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport ρ
    swap
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with v hv; simp [hv]
    have hw' : w ∈ U := h3 hw
    exact ((h1.of_le (by simp)).contDiffAt).smul (hF.contDiffAt (hU.mem_nhds hw'))
  have eq (F : ℂ × ℂ → ℂ) (z : ℂ) (hz : z ∈ tsupport η) : (fun w => ρ w • F w) =ᶠ[𝓝 (z, G z)] F := by
    have := h4.filter_mono (nhds_le_nhdsSet (Set.mem_image_of_mem (fun z => (z, G z)) hz))
    filter_upwards [this] with w hw; simp [hw]
  have s := stokes_compact hG (cd hL) (cd hM) h2.smul_right h2.smul_right hη hc
  have e1 : (fun z => curl (fderiv ℝ (fun w => ρ w • L w) (z, G z)) (fderiv ℝ (fun w => ρ w • M w) (z, G z)) (A z) (B z) * η z)
      = fun z => curl (fderiv ℝ L (z, G z)) (fderiv ℝ M (z, G z)) (A z) (B z) * η z := by
    funext z
    by_cases hz : z ∈ tsupport η
    · rw [(eq L z hz).fderiv_eq, (eq M z hz).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have e2 : (fun z => compX (fun w => ρ w • L w) (fun w => ρ w • M w) G A B z * fderiv ℝ η z I
        - compY (fun w => ρ w • L w) (fun w => ρ w • M w) G A B z * fderiv ℝ η z 1)
      = fun z => compX L M G A B z * fderiv ℝ η z I - compY L M G A B z * fderiv ℝ η z 1 := by
    funext z
    by_cases hz : z ∈ tsupport η
    · have a := (eq L z hz).eq_of_nhds; have b := (eq M z hz).eq_of_nhds
      simp only [compX, compY] at a b ⊢; rw [a, b]
    · simp only [fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply, mul_zero]
  rwa [e1, e2] at s

end Form

/-! ### The calibration form -/

section Calibration
variable {G A B : ℂ → ℂ} {η : ℂ → ℝ} {φ : ℂ → ℂ}

/-- Pairs of points of the upper half-plane. -/
def pairs : Set (ℂ × ℂ) := {w | 0 < w.1.im ∧ 0 < w.2.im}

theorem isOpen_pairs : IsOpen pairs := by
  have hX : IsOpen {w : ℂ × ℂ | (0 : ℝ) < w.1.im} :=
    isOpen_lt continuous_const (continuous_im.comp continuous_fst)
  have hP : IsOpen {w : ℂ × ℂ | (0 : ℝ) < w.2.im} :=
    isOpen_lt continuous_const (continuous_im.comp continuous_snd)
  exact hX.inter hP

theorem contDiffOn_alpha_beta (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) :
    ContDiffOn ℝ 1 (alpha φ) pairs ∧ ContDiffOn ℝ 1 beta pairs := by
  have c1 : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => w.1) pairs := contDiff_fst.contDiffOn
  have c2 : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => w.2) pairs := contDiff_snd.contDiffOn
  have d1 : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => (starRingEnd ℂ) w.1) pairs := (conjCLE.contDiff.comp contDiff_fst).contDiffOn
  have d2 : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => (starRingEnd ℂ) w.2) pairs := (conjCLE.contDiff.comp contDiff_snd).contDiffOn
  have k (c : ℂ) : ContDiffOn ℝ 1 (fun _ : ℂ × ℂ => c) pairs := contDiffOn_const
  have h1 : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => ht w.1) pairs := (k _).mul (c1.add ((k _).mul d1))
  have h2 : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => ht w.2) pairs := (k _).mul (c2.add ((k _).mul d2))
  have n1 : ∀ w ∈ pairs, ht w.1 ≠ 0 := fun w hw => by rw [ht_eq]; exact_mod_cast hw.1.ne'
  have n2 : ∀ w ∈ pairs, ht w.2 ≠ 0 := fun w hw => by rw [ht_eq]; exact_mod_cast hw.2.ne'
  have hN : ContDiffOn ℝ 1 den pairs := ((k _).mul (h2.mul h1)).add ((c2.add ((k _).mul c1)).mul (d2.add ((k _).mul d1)))
  have nN : ∀ w ∈ pairs, den w ≠ 0 := fun w hw => by rw [den_eq]; exact_mod_cast (den_pos hw.1 hw.2).ne'
  have hf : ContDiffOn ℝ 1 field pairs := (((k _).mul h2).mul ((c2.add ((k _).mul c1)).mul (c2.add ((k _).mul d1)))).mul (hN.inv nN)
  have hp : ContDiffOn ℝ 1 (fun w : ℂ × ℂ => φ w.2) pairs :=
    ((hφ.contDiffOn (isOpen_lt continuous_const continuous_im)).restrict_scalars ℝ).comp c2 fun w hw => hw.2
  exact ⟨(((k _).mul ((d2.add ((k _).mul d1)).mul (d2.add ((k _).mul c1)))).mul ((h2.inv n2).mul (hN.inv nN))).add ((k _).mul (hp.mul hf)) |>.add
      (((k _).mul (h2.inv n2)).add ((k _).mul ((c2.add ((k _).mul d1)).inv fun w hw => sub_conj_ne hw.1 hw.2))),
    ((k _).mul (h1.inv n1)).add ((k _).mul ((d2.add ((k _).mul c1)).inv fun w hw => conj_sub_ne hw.1 hw.2))⟩

/-- **Stokes' theorem for the calibration form.** The test function has compact support in the half-plane. -/
theorem stokes_calibration (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z)))
    (hH : ∀ z, 0 < z.im → 0 < (G z).im) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hη' : ∀ z ∈ tsupport η, 0 < z.im) :
    Integrable (fun z => curl (fderiv ℝ (alpha φ) (z, G z)) (fderiv ℝ beta (z, G z)) (A z) (B z) * η z) ∧
      ∫ z, curl (fderiv ℝ (alpha φ) (z, G z)) (fderiv ℝ beta (z, G z)) (A z) (B z) * η z
        = ∫ z, (compX (alpha φ) beta G A B z * fderiv ℝ η z I - compY (alpha φ) beta G A B z * fderiv ℝ η z 1) :=
  stokes isOpen_pairs hG (contDiffOn_alpha_beta hφ).1 (contDiffOn_alpha_beta hφ).2 hη hc fun z hz => ⟨hη' z hz, hH z (hη' z hz)⟩

/-- **The calibration inequality with a test function.** For `η ≥ 0`, up to the integral of `Θ ∧ dη`, `∫ 2 η dA ≤ ∫ 2 (X / P) |c| η dA`. -/
theorem calibration_inequality (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z)))
    (hH : ∀ z, 0 < z.im → 0 < (G z).im) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hη' : ∀ z ∈ tsupport η, 0 < z.im)
    (h0 : ∀ z, 0 ≤ η z) (hν : ∀ p : ℂ, 0 < p.im → p.im ^ 2 * ‖φ p‖ ≤ 1 / 3) (hJ : ∀ᵐ z, 0 < z.im → ‖B z‖ ≤ ‖A z‖)
    (hi : Integrable fun z => 2 * (z.im / (G z).im) * ‖A z + (G z).im ^ 2 * (starRingEnd ℂ) (φ (G z)) * (starRingEnd ℂ) (B z)‖ * (η z / z.im ^ 2)) :
    (∫ z, 2 * (η z / z.im ^ 2)) + ∫ z, (compX (alpha φ) beta G A B z * fderiv ℝ η z I - compY (alpha φ) beta G A B z * fderiv ℝ η z 1)
      ≤ ∫ z, 2 * (z.im / (G z).im) * ‖A z + (G z).im ^ 2 * (starRingEnd ℂ) (φ (G z)) * (starRingEnd ℂ) (B z)‖ * (η z / z.im ^ 2) := by
  obtain ⟨s1, s2⟩ := stokes_calibration hφ hG hH hη hc hη'
  have hq : Continuous fun z => 2 * (η z / z.im ^ 2) := by
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun z => ?_)
    by_cases hz : z ∈ tsupport η
    · have hIm : Continuous (fun v : ℂ => v.im ^ 2) := continuous_im.pow 2
      exact hη.continuous.continuousAt.div hIm.continuousAt (pow_ne_zero 2 (hη' z hz).ne')
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with v hv
      change (0 : ℝ) = η v / v.im ^ 2
      have hv0 : η v = (0 : ℝ) := hv
      rw [hv0, zero_div]
  have hqi : Integrable fun z => 2 * (η z / z.im ^ 2) := by
    refine hq.integrable_of_hasCompactSupport (hc.mono fun z hz => ?_)
    intro h; exact hz (by simp [h])
  rw [← s2, ← integral_add hqi s1]
  refine integral_mono_ae (hqi.add s1) hi ?_
  filter_upwards [hJ] with z hz
  by_cases hs : z ∈ tsupport η
  · have hx := hη' z hs
    have hp := hH z hx
    have key := two_add_curl_le (z := (z, G z)) hx hp (hφ.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hp)) (hν _ hp) (hz hx)
    have h2 : 0 ≤ η z / z.im ^ 2 := div_nonneg (h0 z) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right key h2
    simp only at h3 ⊢
    refine le_trans (le_of_eq ?_) h3
    have : z.im ≠ 0 := hx.ne'
    field_simp
  · simp [image_eq_zero_of_notMem_tsupport hs]
end Calibration

end Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes

#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.Sob.comp
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.Sob.stokes_pair
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.stokes
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.contDiffOn_alpha_beta
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.stokes_calibration
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.calibration_inequality

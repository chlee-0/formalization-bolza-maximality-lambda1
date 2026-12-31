/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeCorrectorIdentification
public import Bolza.NativeSplittingUngated

/-! Antipodal reduction of the two mixed Region II pairings, with the
fixed-member weight parity kept explicit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeMixedCancellation

open MeasureTheory Filter Bundle Complex FormPullback
open scoped Manifold ContDiff ENNReal BigOperators InnerProductSpace ComplexConjugate
open GluedCurve CurveAtlas TraceAssembledNative

section Pairings
variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

/-- An odd integrand has zero integral under a measure-preserving change. -/
theorem integral_weighted_odd (g : Change vol) (w a : X → ℝ)
    (hw : (fun p => w (g.map p)) =ᵐ[vol] w)
    (ha : (fun p => a (g.map p)) =ᵐ[vol] fun p => -a p) :
    ∫ p, w p * a p ∂vol = 0 := by
  have h := g.preserving.integral_comp' (fun p => w p * a p)
  have he : (∫ p, w (g.map p) * a (g.map p) ∂vol) =
      ∫ p, -(w p * a p) ∂vol := by
    apply integral_congr_ae
    filter_upwards [hw, ha] with p hp hq
    rw [hp, hq, mul_neg]
  rw [he, integral_neg] at h
  linarith

/-- The common unit covector factor and conjugation preserve the real
pairing. The opposite column signs therefore make the mixed pairing odd. -/
theorem gradient_pair_odd (g : Change vol) (a b : X → ℂ)
    (ha : g.covector a =ᵐ[vol] -a) (hb : g.covector b =ᵐ[vol] b) :
    (fun p => ⟪a (g.map p), b (g.map p)⟫_ℝ) =ᵐ[vol] fun p => -⟪a p, b p⟫_ℝ := by
  filter_upwards [g.unit, ha, hb] with p hp hpa hpb
  have hinv : ⟪g.covector a p, g.covector b p⟫_ℝ =
      ⟪a (g.map p), b (g.map p)⟫_ℝ := by
    unfold Change.covector
    rw [mul_comm _ (g.phase p), mul_comm _ (g.phase p), FrameChange.inner_multiply,
      Complex.sq_norm, hp, one_mul]
    cases g.anti <;> simp [twist, Complex.inner, Complex.mul_re, Complex.mul_im]
  rw [← hinv, hpa, hpb]
  exact inner_neg_left _ _

variable {V Ev Ef Dir : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup Ev] [Module ℝ Ev]
  [AddCommGroup Ef] [Module ℝ Ef] [AddCommGroup Dir] [Module ℝ Dir]

/-- The signed mass cross term on the exact trace columns. The two scalar
weight parities are independent inputs to the integral proof. -/
theorem hcross_of_parity (D : RawData V Ev Ef Dir X) (g : Change vol)
    (hM : ∀ i, (D.Mm - 2 • D.Mψ) (D.F i) (D.u i) =
      ∫ p, (D.m p - 2 * D.psiF p) * (D.value (D.F i) p * D.value (D.u i) p) ∂vol)
    (hF : ∀ i, (fun p => D.value (D.F i) (g.map p)) =ᵐ[vol]
      fun p => -D.value (D.F i) p)
    (hU : ∀ i, (fun p => D.value (D.u i) (g.map p)) =ᵐ[vol] D.value (D.u i))
    (hm : (fun p => D.m (g.map p)) =ᵐ[vol] D.m)
    (hψ : (fun p => D.psiF (g.map p)) =ᵐ[vol] D.psiF) :
    ∑ i, (D.Mm - 2 • D.Mψ) (D.F i) (D.u i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [hM]
  apply integral_weighted_odd g (fun p => D.m p - 2 * D.psiF p)
    (fun p => D.value (D.F i) p * D.value (D.u i) p)
  · filter_upwards [hm, hψ] with p hmp hψp
    rw [hmp, hψp]
  · filter_upwards [hF i, hU i] with p hFp hUp
    rw [hFp, hUp, neg_mul]

/-- The mixed quadratic form is the native gradient pairing with weight
`‖nu‖²` and the same factor eight as its diagonal formula. -/
theorem quadratic_pairing (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (nu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hnu : AEStronglyMeasurable nu vol) (hb : ∀ᵐ p ∂vol, ‖nu p‖ ≤ k) (u v : V) :
    HigherEnergy.quadratic vol d hd nu k hk hnu hb u v =
      8 * ∫ p, ‖nu p‖ ^ 2 * ⟪d u p, d v p⟫_ℝ ∂vol := by
  rw [HigherEnergy.quadratic_apply, NonlinearForm.integralForm_apply]
  have he : (fun p => ⟪HigherEnergy.weighted d nu u p, HigherEnergy.weighted d nu v p⟫_ℝ) =
      fun p => ‖nu p‖ ^ 2 * ⟪d u p, d v p⟫_ℝ := by
    funext p
    change ⟪(‖nu p‖ : ℂ) * d u p, (‖nu p‖ : ℂ) * d v p⟫_ℝ = _
    rw [FrameChange.inner_multiply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  rw [he]
  ring

/-- The quadratic energy cross term, conditional on evenness of the
squared modulus at this fixed member. -/
theorem hq2_of_parity (D : RawData V Ev Ef Dir X) (g : Change vol)
    (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (nu : X → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hnu : AEStronglyMeasurable nu vol) (hb : ∀ᵐ p ∂vol, ‖nu p‖ ≤ k)
    (hQb : D.Qb = HigherEnergy.quadratic vol d hd nu k hk hnu hb)
    (hF : ∀ i, g.covector (d (D.F i)) =ᵐ[vol] -d (D.F i))
    (hU : ∀ i, g.covector (d (D.u i)) =ᵐ[vol] d (D.u i))
    (hw : (fun p => ‖nu (g.map p)‖ ^ 2) =ᵐ[vol] fun p => ‖nu p‖ ^ 2) :
    ∑ i, D.Qb (D.F i) (D.u i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [hQb, quadratic_pairing d hd nu k hk hnu hb, integral_weighted_odd g _ _ hw
    (gradient_pair_odd g _ _ (hF i) (hU i)), mul_zero]

/-- The weak inverse of an even load is even when the same action
preserves the resolvent form and acts on the values by pullback. -/
theorem solution_even_of_load_even {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : CoerciveForm H) (ell : StrongDual ℝ H)
    (g : Change vol) (m : X → ℝ) (value : H → X → ℝ)
    (R : H →ₗ[ℝ] H) (hRs : Function.Surjective R)
    (hform : ∀ u v, C.form (R u) (R v) = C.form u v)
    (hvalue : ∀ u, value (R u) =ᵐ[vol] fun p => value u (g.map p))
    (hload : ∀ v, ell v = ∫ p, m p * value v p ∂vol)
    (hm : (fun p => m (g.map p)) =ᵐ[vol] m) :
    (fun p => value (C.solve ell) (g.map p)) =ᵐ[vol] value (C.solve ell) := by
  have hL (v : H) : ell (R v) = ell v := by
    rw [hload (R v), hload v, ← g.preserving.integral_comp' (fun p => m p * value v p)]
    apply integral_congr_ae
    filter_upwards [hm, hvalue v] with p hp hv
    rw [hp, hv]
  have hw (v : H) : C.form (R (C.solve ell)) v = ell v := by
    obtain ⟨z, rfl⟩ := hRs v
    rw [hform, CoerciveForm.solve_weak, hL]
  obtain ⟨u, hu, hunique⟩ := C.existsUnique_weak ell
  have he := (hunique _ hw).trans (hunique _ (C.solve_weak ell)).symm
  have hv := hvalue (C.solve ell)
  rw [he] at hv
  exact hv.symm

end Pairings

section Native
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "cover" => MeasurableFrame.canonicalCover
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw cover G.rho
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "NU" => GeneratorTransport.sourceSelected cover G.rho

set_option maxHeartbeats 5000000 in
/-- The physical gradient signs follow from the same native antipodal
action, with the mixed pair on the aligned frame and installed correctors. -/
theorem column_laws {Ev Ef Dir : Type*}
    [AddCommGroup Ev] [Module ℝ Ev] [AddCommGroup Ef] [Module ℝ Ef]
    [AddCommGroup Dir] [Module ℝ Dir] :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (D : RawData H0 Ev Ef Dir Space) (d : H0 →ₗ[ℝ] (Space → ℂ)),
      (∀ v, d v =ᵐ[mu0] RAW (GRAD v)) →
      D.χ = NativeCorrectorIdentification.frozen G A → D.M = M0n →
      (∀ i j, M0n (D.basis i) (D.basis j) = if i = j then 1 else 0) →
      (∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ i, R (D.basis i) ∈ Submodule.span ℝ (Set.range D.basis)) →
      (∀ i, (fun p => (sv (D.trial i) : Space → ℝ) (Antipodal.antipodal p)) =ᵐ[mu0]
        fun p => -(sv (D.trial i) : Space → ℝ) p) →
      ∃ (R : H0 →ₗ[ℝ] H0) (g : Change mu0),
        (∀ p, g.map p = Antipodal.antipodal p) ∧
        (∀ u, (sv (R u) : Space → ℝ) =ᵐ[mu0] fun p => (sv u : Space → ℝ) (g.map p)) ∧
        (∀ u v, D0n (R u) (R v) = D0n u v) ∧
        (∀ u v, M0n (R u) (R v) = M0n u v) ∧ Function.Surjective R ∧
        (∀ i, (fun p => (sv (D.F i) : Space → ℝ) (g.map p)) =ᵐ[mu0]
          fun p => -(sv (D.F i) : Space → ℝ) p) ∧
        (∀ i, (fun p => (sv (D.u i) : Space → ℝ) (g.map p)) =ᵐ[mu0]
          (sv (D.u i) : Space → ℝ)) ∧
        (∀ i, g.covector (d (D.F i)) =ᵐ[mu0] -d (D.F i)) ∧
        (∀ i, g.covector (d (D.u i)) =ᵐ[mu0] d (D.u i)) ∧
        (∀ n, g.beltrami (NU n) = -NU n) ∧
        (∀ n, g.beltrami (I • NU n) = I • NU n) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro D d hd hχ hM hON hSpan hTrial
  obtain ⟨R, g, hVal, hDir, hMass, hMap, _, hGrad, hBX, hBY, _, hSurj, hOdd, _, hFrame⟩ :=
    AntipodalFrame.antipodal_frame G A
  have hInherit (S : H0 →ₗ[ℝ] H0) (hSD : ∀ u v, D0n (S u) (S v) = D0n u v)
      (hSM : ∀ u v, M0n (S u) (S v) = M0n u v) (hSs : Function.Surjective S)
      (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3) (hLaw : ∀ i, S (D.trial i) = c i • D.trial (σ i))
      (i : Fin 3) : S (D.F i) = c i • D.F (σ i) := by
    simp only [RawData.F, hM, TraceProjectionInputs.alignedFrame, map_smul,
      FormCharacterFrame.proj_law M0n D.basis hON S hSM (hSpan S hSD hSM hSs)
        D.trial c σ hLaw]
    exact smul_comm _ _ _
  obtain ⟨hF, hDF⟩ := hFrame D.trial D.F (fun i => hOdd _ (hTrial i)) hInherit
  have hVal' (u : H0) : (sv (R u) : Space → ℝ) =ᵐ[mu0]
      fun p => (sv u : Space → ℝ) (g.map p) := by
    simpa only [hMap] using hVal u
  have hU (i : Fin 3) : (fun p => (sv (D.u i) : Space → ℝ) (g.map p)) =ᵐ[mu0]
      (sv (D.u i) : Space → ℝ) := by
    simpa only [hMap] using NativeCorrectorIdentification.u_value_even G A D hχ i
  refine ⟨R, g, hMap, hVal', hDir, hMass, hSurj, ?_, hU, hDF d hd, ?_, hBX, hBY⟩
  · intro i
    have he : R (D.F i) = (-1 : ℝ) • D.F i := by
      rw [hF i, neg_one_smul]
    have h := T3NativeGeneratorAction.ae_of_law G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R _ hVal' _ _ (-1) he
    simpa only [neg_mul, one_mul] using h
  · intro i
    have hu := T3NativeGeneratorAction.eq_smul_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (R (D.u i)) (D.u i) 1
      ((hVal' (D.u i)).trans ((hU i).trans (Filter.Eventually.of_forall fun p => by simp)))
    have hu' : R (D.u i) = D.u i := by simpa only [one_smul] using hu
    simpa only [hu'] using (hGrad d hd (D.u i)).symm

set_option maxHeartbeats 3000000 in
/-- The antipodal signs swap the real block of the member. Norm invariance
of the unit transport factor gives equality with the changed member. -/
theorem nativeMu_norm_swap {vol : Measure Space} (g : Change vol)
    (hX : ∀ n, g.beltrami (NU n) = -NU n)
    (hY : ∀ n, g.beltrami (I • NU n) = I • NU n)
    (x y : Fin 3 → ℝ) :
    (fun p => ‖T3NativeFullEnergy.nativeMu G x y (g.map p)‖ ^ 2) =ᵐ[vol]
      fun p => ‖T3NativeFullEnergy.nativeMu G (-x) y p‖ ^ 2 := by
  let B : (Space → ℂ) →ₗ[ℝ] (Space → ℂ) := {
    toFun := g.beltrami
    map_add' := fun f h => by
      funext p
      simp only [Change.beltrami, Pi.add_apply]
      cases g.anti <;> simp [twist, add_mul]
    map_smul' := fun r f => by
      change g.beltrami (r • f) = r • g.beltrami f
      rw [← CharacterPremiseLaws.smul_ofReal r f, ChangeComp.beltrami_smul,
        CharacterPremiseLaws.smul_ofReal] }
  have hBX (n : Fin 3) : B (NU n) = -NU n := hX n
  have hBY (n : Fin 3) : B (I • NU n) = I • NU n := hY n
  have hB : B (T3NativeFullEnergy.nativeMu G x y) = T3NativeFullEnergy.nativeMu G (-x) y := by
    rw [NativeSplittingUngated.nativeMu_decomposition G x y,
      NativeSplittingUngated.nativeMu_decomposition G (-x) y]
    simp only [map_add, map_sum, map_smul, hBX, hBY, map_neg, Pi.smul_apply, Pi.neg_apply,
      smul_neg, neg_smul]
  change g.beltrami (T3NativeFullEnergy.nativeMu G x y) = _ at hB
  filter_upwards [g.unit] with p hp
  rw [← hB]
  have hu : ‖g.phase p‖ = 1 := by
    have hs : ‖g.phase p‖ ^ 2 = 1 := (Complex.sq_norm _).trans hp
    nlinarith [norm_nonneg (g.phase p)]
  have ht (z : ℂ) : ‖twist g.anti z‖ = ‖z‖ := by
    cases g.anti <;> simp [twist]
  simp [Change.beltrami, norm_pow, hu, ht]

end Native

/-- The exact pointwise condition for the block sign swap to fix the weight. -/
theorem normSq_sign_swap_iff (a b : ℂ) : ‖-a + b‖ ^ 2 = ‖a + b‖ ^ 2 ↔
    (a * conj b).re = 0 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> nlinarith

end Bolza.NativeMixedCancellation

#print axioms Bolza.NativeMixedCancellation.integral_weighted_odd
#print axioms Bolza.NativeMixedCancellation.gradient_pair_odd
#print axioms Bolza.NativeMixedCancellation.hcross_of_parity
#print axioms Bolza.NativeMixedCancellation.quadratic_pairing
#print axioms Bolza.NativeMixedCancellation.hq2_of_parity
#print axioms Bolza.NativeMixedCancellation.solution_even_of_load_even
#print axioms Bolza.NativeMixedCancellation.column_laws
#print axioms Bolza.NativeMixedCancellation.nativeMu_norm_swap
#print axioms Bolza.NativeMixedCancellation.normSq_sign_swap_iff

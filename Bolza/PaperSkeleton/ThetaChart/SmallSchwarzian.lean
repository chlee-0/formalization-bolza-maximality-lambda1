/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Reference
import Bolza.PaperSkeleton.ThetaChart.FieldInverse
import Bolza.PaperSkeleton.ThetaChart.HolomorphicDerivative
import Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution
import Bolza.PaperSkeleton.ThetaChart.QCAffineSchwarzianBound
import Bolza.PaperSkeleton.ThetaChart.QCComparisonSchwarzian
import Bolza.PaperSkeleton.ThetaChart.QCPlanarSchwarzianReadout
import Bolza.WPNativeReflectedBanach

/-! Each small deck-covariant quadratic on the lower half-plane is the
Schwarzian of the normalized solution of a small harmonic field.
The lift adapter connects it to the marked surface. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.SmallSchwarzian

open Complex Filter Metric MeasureTheory Set Topology Model RiemannDynamics
open BoundaryAgreement (den_ne real_im)
open KYBall.KYRatioSchwarzian (logDerivative)
open KYBall.KYSchwarzianMobius (mobius)
open ProjectiveDeckCovariance (hasDerivAt_real)
open QCLocalWeyl (differentiableOn_of_coefficient_zero)
open QCAffineSchwarzianBound (LowerNehari)
open QCSchwarzianFormula (iterated schwarzian_eq_iterated)
open ThetaFamily.Dumbbell.DistortionMetric (IntrinsicBilipschitz)
open PositiveBall (PositiveLift)
open PositiveLiftSolution (beltramiCoeff beltramiCoeff_eq_zero_below)
open WPNativeQuadraticPullback (upperExpression_apply deckDerivative)
open WPNativeReflectedBanach WPNativeReflectedDeckAction
open WPNativeReflectedHarmonic (Lower mirrorUpper)
open scoped ComplexConjugate UpperHalfPlane

attribute [local instance] lowerTopology reflectedComplete

local notation "E" => BoundedContinuousFunction Lower ℂ
local notation "S" => KYBall.KYRatioSchwarzian.schwarzian
local notation "M" => BoundaryAgreement.real

/-- The open lower half-plane. -/
abbrev Low : Set ℂ := {z : ℂ | z.im < 0}

theorem low_open : IsOpen Low := isOpen_lt continuous_im continuous_const

/-- The statement of `ProjectiveDeck.projective` for a normalized solution. -/
def Projective : Prop :=
  ∀ {X : Surface} {f : ℂ → ℂ} {b : BeltramiCoeff},
    IsQCAnalytic f b → f 0 = 0 → f 1 = 1 →
    (∀ (g : X.group) (p q r s : ℝ), p * s - q * r = 1 →
      (∀ z : ℍ, (((g : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = M p q r s z) →
      ∀ᵐ z : ℂ, b.μ (M p q r s z) * ((r : ℂ) * z + s) ^ 2 =
        b.μ z * conj ((r : ℂ) * z + s) ^ 2) →
    ∀ (g : X.group) (v : Lower),
      ∃ a b c d : ℂ, c * f v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
        (f ∘ lowerExpression (g : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ f)

/-- The statement of `ProjectiveDeck.positiveLift_projective` on the actual coefficient. -/
def PositiveLiftProjective : Prop :=
  ∀ {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) {F : ℂ → ℂ},
    IsQCAnalytic F (beltramiCoeff hk hf hU) → F 0 = 0 → F 1 = 1 →
    ∀ (γ : X.group) (v : Lower),
      ∃ a b c d : ℂ, c * F v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
        (F ∘ lowerExpression (γ : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ F)

/-- The variational affine-family statement in the main iterated-derivative convention. -/
def AffineSolutionFamily : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧
    ∀ (κ ν : ℂ → ℂ) (m cap : ℝ), Measurable κ → Measurable ν →
      (∀ z, ‖κ z‖ ≤ m) → (∀ z, ‖ν z‖ ≤ cap) →
      (∀ z : ℂ, z.im ≤ 0 → κ z = 0) → (∀ z : ℂ, z.im ≤ 0 → ν z = 0) →
      m < 1 → 0 < cap →
      ∃ W : ℂ → ℂ → ℂ,
        (∀ t : ℂ, ‖t‖ < (1 - m) / cap → ∃ b : BeltramiCoeff,
          (∀ z, b.μ z = κ z + t * ν z) ∧ IsQCAnalytic (W t) b ∧
          W t 0 = 0 ∧ W t 1 = 1) ∧
        (∀ z : ℂ, z.im < 0 →
          AnalyticOnNhd ℂ (fun t => W t z) {t : ℂ | ‖t‖ < (1 - m) / cap}) ∧
        (∀ z : ℂ, z.im < 0 →
          AnalyticOnNhd ℂ (fun t => iterated (W t) z) {t : ℂ | ‖t‖ < (1 - m) / cap}) ∧
        ((∀ z, κ z = 0) → ∀ z : ℂ, z.im < 0 →
          HasDerivAt (fun t => iterated (W t) z)
            (c * ∫ ζ in {ζ : ℂ | 0 < ζ.im}, ν ζ / (ζ - z) ^ 4) 0)

/-- The statement of `Variational.exists_reproducing_constant`. -/
def ReproducingFormula : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ (φ : ℂ → ℂ) (B : ℝ),
    DifferentiableOn ℂ φ Low →
    (∀ z : ℂ, z.im < 0 → (2 * z.im) ^ 2 * ‖φ z‖ ≤ B) →
    ∀ z : ℂ, z.im < 0 →
      (∫ ζ in {ζ : ℂ | 0 < ζ.im},
        (c * (ζ - starRingEnd ℂ ζ) ^ 2 * φ (starRingEnd ℂ ζ)) / (ζ - z) ^ 4) = φ z

/-- The Beltrami coefficient on the plane of a weighted quadratic `Q` on the lower half-plane. -/
def coef (Q : E) (z : ℂ) : ℂ := -2 * liftLinear Q (conj z)

theorem coef_upper (Q : E) (z : ℍ) : coef Q z = -2 * Q (mirrorLower z) := congrArg (-2 * ·) (lift_at Q (mirrorLower z))

theorem coef_off (Q : E) {z : ℂ} (hz : z.im ≤ 0) : coef Q z = 0 := by
  simp [coef, liftLinear, not_lt.mpr hz]

theorem coef_add (Q R : E) (t z : ℂ) : coef (Q + t • R) z = coef Q z + t * coef R z := by
  simp only [coef, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem coef_le (Q : E) (z : ℂ) : ‖coef Q z‖ ≤ 2 * ‖Q‖ := by
  by_cases hz : 0 < z.im
  · have := coef_upper Q ⟨z, hz⟩
    change coef Q z = _ at this
    rw [this, norm_mul, norm_neg, Complex.norm_ofNat]
    gcongr
    exact Q.norm_coe_le_norm _
  · rw [coef_off Q (not_lt.mp hz), norm_zero]; positivity

/-- The coefficient admits a uniform pointwise bound strictly below one. -/
def SubunitCoefficient (Q : E) : Prop :=
  ∃ m : ℝ, m < 1 ∧ ∀ z : ℂ, ‖coef Q z‖ ≤ m

theorem subunitCoefficient_iff (Q : E) : SubunitCoefficient Q ↔ 2 * ‖Q‖ < 1 := by
  constructor
  · rintro ⟨m, hm, hBound⟩
    have hm₀ : 0 ≤ m := (norm_nonneg _).trans (hBound 0)
    have hmHalf : 0 ≤ m / 2 := div_nonneg hm₀ (by norm_num)
    have hQ : ‖Q‖ ≤ m / 2 := (BoundedContinuousFunction.norm_le hmHalf).2 (fun v => by
      have h := hBound (mirrorUpper v : ℂ)
      change ‖coef Q (mirrorUpper v : ℂ)‖ ≤ m at h
      rw [coef_upper Q (mirrorUpper v), lower_upper, norm_mul, norm_neg, Complex.norm_ofNat] at h
      linarith)
    linarith
  · intro h
    exact ⟨2 * ‖Q‖, h, coef_le Q⟩

theorem coef_measurable (Q : E) : Measurable (coef Q) := by
  classical
  have h : Measurable (liftLinear Q) := by
    have := (lift_continuousOn Q).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const low_open.measurableSet
    convert this using 1
    funext z
    by_cases hz : z ∈ Low
    · exact (piecewise_eq_of_mem _ _ _ hz).symm
    · exact (show liftLinear Q z = 0 by simp [liftLinear, show ¬ z.im < 0 from hz]).trans (piecewise_eq_of_notMem Low (liftLinear Q) (fun _ => (0 : ℂ)) hz).symm
  exact (h.comp continuous_conj.measurable).const_mul _

/-- `g` is the normalized plane solution for `Q`. -/
def Solves (Q : E) (g : ℂ → ℂ) : Prop := ∃ b : BeltramiCoeff, (∀ z, b.μ z = coef Q z) ∧ IsQCAnalytic g b ∧ g 0 = 0 ∧ g 1 = 1

theorem Solves.unique {Q : E} {f g : ℂ → ℂ} (hf : Solves Q f) (hg : Solves Q g) : f = g := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  obtain ⟨hQC, hf₀, hf₁⟩ := hf
  have hQC' : IsQCAnalytic f b :=
    QCAffineTransport.IsQCAnalytic.congr_coeff hQC
      (Eventually.of_forall fun z => (ha z).trans (hb z).symm)
  exact (mrmt_unique_normalized b).unique ⟨hQC', hf₀, hf₁⟩ hg

theorem exists_solves {Q : E} (h : 2 * ‖Q‖ < 1) : ∃ g, Solves Q g := by
  let b : BeltramiCoeff := ⟨coef Q, coef_measurable Q,
    (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (coef_le Q))).trans_lt (ENNReal.ofReal_lt_one.mpr h)⟩
  obtain ⟨g, hg⟩ := (mrmt_unique_normalized b).exists
  exact ⟨g, b, fun _ => rfl, hg⟩

theorem Solves.low {Q : E} {g : ℂ → ℂ} (h : Solves Q g) : DifferentiableOn ℂ g Low ∧ InjOn g Low ∧ ∀ z ∈ Low, deriv g z ≠ 0 := by
  obtain ⟨b, hb, hg, -⟩ := h
  have hd : DifferentiableOn ℂ g Low := differentiableOn_of_coefficient_zero hg low_open
    (Eventually.of_forall fun z hz => by rw [hb, coef_off Q (le_of_lt hz)])
  have hInj : InjOn g Low := (hg.1.1.homeomorph g).injective.injOn
  exact ⟨hd, hInj, fun z hz => HolomorphicDerivative.deriv_ne_zero_of_injOn low_open hd hInj hz⟩

theorem Solves.schwarzian_eq {Q : E} {g : ℂ → ℂ} (h : Solves Q g) {z : ℂ} (hz : z.im < 0) :
    iterated g z = S g z :=
  (schwarzian_eq_iterated (h.low.1.analyticOnNhd low_open z hz) (h.low.2.2 z hz)).symm

private theorem weighted_bound (hNehari : LowerNehari) {g : ℂ → ℂ}
    (hHol : DifferentiableOn ℂ g Low) (hInj : InjOn g Low) (v : Lower) :
    v.val.im ^ 2 * ‖S g v.val‖ ≤ 3 / 2 := by
  have hDeriv := HolomorphicDerivative.deriv_ne_zero_of_injOn low_open hHol hInj v.property
  have hBound := hNehari g hHol hInj v.val v.property
  rw [← schwarzian_eq_iterated (hHol.analyticOnNhd low_open v.val v.property) hDeriv] at hBound
  calc
    v.val.im ^ 2 * ‖S g v.val‖ = ((2 * v.val.im) ^ 2 * ‖S g v.val‖) / 4 := by ring
    _ ≤ 3 / 2 := by linarith

/-- The weighted Nehari bound on one evaluation of the solution. -/
theorem Solves.bound_of_upstream {Q : E} {g : ℂ → ℂ} (h : Solves Q g)
    (hNehari : LowerNehari) (v : Lower) : v.val.im ^ 2 * ‖S g v.val‖ ≤ 3 / 2 :=
  weighted_bound hNehari h.low.1 h.low.2.1 v

theorem schwarzian_differentiable {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g Low) (h0 : ∀ z ∈ Low, deriv g z ≠ 0) : DifferentiableOn ℂ (S g) Low := by
  intro z hz
  have ha := hd.analyticOnNhd low_open z hz
  have hl : AnalyticAt ℂ (logDerivative (deriv g)) z := ha.deriv.deriv.div ha.deriv (h0 z hz)
  exact (hl.deriv.sub ((hl.pow 2).div analyticAt_const (by norm_num))).differentiableAt.differentiableWithinAt

private theorem algebra {a b u : ℂ} {y : ℝ} (hy : y ≠ 0) (hu : u ≠ 0)
    (h : a / (((-(y / normSq u)) ^ 2 : ℝ) : ℂ) * conj (u ^ 2)⁻¹ ^ 2 = b / (((-y) ^ 2 : ℝ) : ℂ)) : a * u ^ 2 = b * conj u ^ 2 := by
  have hc : conj u ≠ 0 := (map_ne_zero _).mpr hu
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  push_cast at h
  rw [normSq_eq_conj_mul_self, map_inv₀, map_pow] at h
  have e : a / (-((y : ℂ) / (conj u * u))) ^ 2 * ((conj u ^ 2)⁻¹) ^ 2 = a * u ^ 2 / (conj u ^ 2 * y ^ 2) := by field_simp
  rw [e, neg_sq, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hy')) (pow_ne_zero 2 hy')] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hy')
  linear_combination h

/-- The coefficient of a deck-covariant quadratic is invariant. -/
theorem coef_invariant {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (Q : reflectedSpace Γ) (g : Γ) {p q r s : ℝ} (h : p * s - q * r = 1)
    (hγ : ∀ z : ℍ, (((g : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = M p q r s z) (z : ℂ) :
    coef Q.val (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = coef Q.val z * conj ((r : ℂ) * z + s) ^ 2 := by
  by_cases hz : 0 < z.im
  swap
  · have : (M p q r s z).im ≤ 0 := by
      rw [real_im h]
      exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) (normSq_nonneg _)
    rw [coef_off _ this, coef_off _ (not_lt.mp hz), zero_mul, zero_mul]
  let Z : ℍ := ⟨z, hz⟩
  have dz := den_ne h hz
  have hUpper : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have hder : deckDerivative (g : ℍ ≃ᵢ ℍ) Z = (((r : ℂ) * z + s) ^ 2)⁻¹ := by
    refine ((hasDerivAt_real h dz).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hUpper.mem_nhds hz] with w hw
    exact (upperExpression_apply (g : ℍ ≃ᵢ ℍ) ⟨w, hw⟩).trans (hγ _)
  have key := ((mem_reflectedSpace Γ Q.val).mp Q.property).2 g (mirrorLower Z)
  have e1 : deckEquiv (g : ℍ ≃ᵢ ℍ) (mirrorLower Z) = mirrorLower ((g : ℍ ≃ᵢ ℍ) Z) :=
    mirrorUpper_injective (by rw [mirror_deck, upper_lower, upper_lower])
  have e2 : mirrorDerivative (g : ℍ ≃ᵢ ℍ) (mirrorLower Z) = conj (((r : ℂ) * z + s) ^ 2)⁻¹ := by
    rw [mirrorDerivative, upper_lower, hder]
  have e3 (W : ℍ) : (mirrorLower W).val.im = -(W : ℂ).im := by simp [mirrorLower]
  rw [e1, e2, recover_at, recover_at, e3, e3, hγ, real_im h] at key
  have := algebra (y := (Z : ℂ).im) (ne_of_gt hz) dz key
  have e4 : coef Q.val (M p q r s z) = -2 * Q.val (mirrorLower ((g : ℍ ≃ᵢ ℍ) Z)) := by
    rw [← coef_upper, hγ]
  have e5 : coef Q.val z = -2 * Q.val (mirrorLower Z) := coef_upper Q.val Z
  rw [e4, e5]
  linear_combination -2 * this

/-- A bounded covariant holomorphic quadratic is an element of the space. -/
theorem exists_quadratic (Γ : Subgroup (ℍ ≃ᵢ ℍ)) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Low)
    (hDeck : ∀ (g : Γ) (v : Lower), φ (deckEquiv (g : ℍ ≃ᵢ ℍ) v).val * mirrorDerivative (g : ℍ ≃ᵢ ℍ) v ^ 2 = φ v.val)
    {N : ℝ} (hN0 : 0 ≤ N) (hN : ∀ v : Lower, v.val.im ^ 2 * ‖φ v.val‖ ≤ N) :
    ∃ P : reflectedSpace Γ, ‖P‖ ≤ N ∧ ∀ v : Lower, P.val v = ((v.val.im ^ 2 : ℝ) : ℂ) * φ v.val := by
  have hc : Continuous fun v : Lower => φ v.val := hφ.continuousOn.comp_continuous lower_val_continuous fun v => v.property
  have hr (v : Lower) := recover_weightedBCF (fun v : Lower => φ v.val) hc N hN v
  refine ⟨⟨weightedBCF (fun v => φ v.val) hc N hN, (mem_reflectedSpace Γ _).mpr ⟨hφ.congr fun v hv => hr ⟨v, hv⟩, fun g v => ?_⟩⟩, ?_, fun v => rfl⟩
  · rw [hr, hr]; exact hDeck g v
  · refine (BoundedContinuousFunction.norm_le hN0).mpr fun v => ?_
    change ‖weightedBCF (fun v : Lower => φ v.val) hc N hN v‖ ≤ N
    rw [weightedBCF_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hN v

private theorem exists_normalized_image (hNehari : LowerNehari)
    (B : Reference.BolzaWitness) {F : ℂ → ℂ}
    (hHol : DifferentiableOn ℂ F Low) (hInj : InjOn F Low)
    (hGerm : ∀ (γ : B.geometry.group) (v : Lower),
      ∃ a b c d : ℂ, c * F v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
        (F ∘ lowerExpression (γ : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ F)) :
    ∃ P : reflectedSpace B.geometry.group,
      ‖P‖ ≤ 3 / 2 ∧ ∀ v : Lower, P.val v = ((v.val.im ^ 2 : ℝ) : ℂ) * S F v.val := by
  have hDeriv (z : ℂ) (hz : z ∈ Low) : deriv F z ≠ 0 :=
    HolomorphicDerivative.deriv_ne_zero_of_injOn low_open hHol hInj hz
  exact exists_quadratic _ (schwarzian_differentiable hHol hDeriv)
    (QCComparisonSchwarzian.deck_covariance B.geometry F
      (hHol.analyticOnNhd low_open) (fun v => hDeriv v.val v.property) hGerm)
    (by norm_num) (weighted_bound hNehari hHol hInj)

/-- The Schwarzian of the solution of `Q` is again an element of the space. -/
theorem exists_image (hProjective : Projective) (hNehari : LowerNehari)
    (B : Reference.BolzaWitness) (Q : reflectedSpace B.geometry.group) : ∃ P : reflectedSpace B.geometry.group,
    ∀ g, Solves Q.val g → ∀ v : Lower, P.val v = ((v.val.im ^ 2 : ℝ) : ℂ) * S g v.val := by
  by_cases hs : ∃ g, Solves Q.val g
  swap
  · exact ⟨0, fun g hg => absurd ⟨g, hg⟩ hs⟩
  obtain ⟨g, hg⟩ := hs
  obtain ⟨b, hb, hq, h0, h1⟩ := id hg
  obtain ⟨P, -, hP⟩ := exists_normalized_image hNehari B hg.low.1 hg.low.2.1
    (hProjective (X := Reference.surface B) hq h0 h1 fun γ p q r s h hγ =>
      Eventually.of_forall fun z => by
        rw [hb (M p q r s z), hb z]
        exact coef_invariant Q γ h hγ z)
  exact ⟨P, fun f hf => by rw [hf.unique hg]; exact hP⟩

/-- The actual bounded coefficient of a positive lift has an image in the
same reflected space as the harmonic coefficients. -/
theorem exists_image_of_positiveLift_of_upstream (hLiftProjective : PositiveLiftProjective)
    (hNehari : LowerNehari) (B : Reference.BolzaWitness) {Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : (Reference.surface B).carrier ≃ₜ Y.carrier}
    (hf : IntrinsicBilipschitz (X := Reference.surface B) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) {F : ℂ → ℂ}
    (hF : IsQCAnalytic F (beltramiCoeff hk hf hU)) (h₀ : F 0 = 0) (h₁ : F 1 = 1) :
    ∃ P : reflectedSpace B.geometry.group,
      ‖P‖ ≤ 3 / 2 ∧ ∀ v : Lower, P.val v = ((v.val.im ^ 2 : ℝ) : ℂ) * S F v.val := by
  have hHol : DifferentiableOn ℂ F Low := differentiableOn_of_coefficient_zero hF low_open
    (Eventually.of_forall fun z hz =>
      beltramiCoeff_eq_zero_below hk hf hU z (le_of_lt (show z.im < 0 from hz)))
  exact exists_normalized_image hNehari B hHol (hF.1.1.homeomorph F).injective.injOn
    (hLiftProjective hk hf hU hF h₀ h₁)

/-- The value at one point of the lower half-plane. -/
def reading (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (v : Lower) : reflectedSpace Γ →ₗ[ℂ] ℂ where
  toFun Q := Q.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of `Q` in the form of the reproducing formula. -/
theorem coef_reproducing (Q : E) {ζ : ℂ} (hζ : 0 < ζ.im) : coef Q ζ = 1 / 2 * ((ζ - conj ζ) ^ 2 * recoverLinear Q (conj ζ)) := by
  have hy : (ζ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hζ.ne'
  have e : recoverLinear Q (conj ζ) = liftLinear Q (conj ζ) / (((conj ζ).im ^ 2 : ℝ) : ℂ) := rfl
  have e2 : (ζ - conj ζ) ^ 2 = -4 * (ζ.im : ℂ) ^ 2 := by
    rw [sub_conj]; push_cast; linear_combination 4 * (ζ.im : ℂ) ^ 2 * I_sq
  rw [e, e2, coef, conj_im]
  push_cast
  field_simp <;> ring

/-- `Ψ` sends `Q` to the weighted Schwarzian of its normalized solution. -/
def IsImage {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (Ψ : reflectedSpace Γ → reflectedSpace Γ) : Prop :=
  ∀ Q g, Solves Q.val g → ∀ v : Lower, (Ψ Q).val v = ((v.val.im ^ 2 : ℝ) : ℂ) * S g v.val

/-- A map whose evaluations are the weighted Schwarzians of the harmonic solutions. -/
theorem exists_image_map_of_upstream (hProjective : Projective) (hNehari : LowerNehari)
    (B : Reference.BolzaWitness) :
    ∃ Ψ : reflectedSpace B.geometry.group → reflectedSpace B.geometry.group, IsImage Ψ := by
  choose Ψ hΨ using exists_image hProjective hNehari B
  exact ⟨Ψ, hΨ⟩

variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {Ψ : reflectedSpace Γ → reflectedSpace Γ}

theorem IsImage.read (h : IsImage Ψ) {Q : reflectedSpace Γ} {g : ℂ → ℂ} (hg : Solves Q.val g) (v : Lower) :
    reading Γ v (Ψ Q) = ((v.val.im ^ 2 : ℝ) : ℂ) * iterated g v.val := by
  rw [hg.schwarzian_eq v.property]; exact h Q g hg v

theorem solves_zero : Solves 0 id :=
  ⟨QCAffineTransport.BeltramiCoeff.zero, fun z => by
    simp only [coef, map_zero, Pi.zero_apply, mul_zero]
    rfl, QCAffineTransport.isQCAnalytic_id, rfl, rfl⟩

theorem schwarzian_id (z : ℂ) : S id z = 0 := by
  have h1 : deriv (id : ℂ → ℂ) = fun _ => 1 := by funext z; exact deriv_id z
  have h2 : logDerivative (deriv (id : ℂ → ℂ)) = fun _ => 0 := by funext z; simp only [logDerivative, h1, deriv_const, zero_div]
  rw [KYBall.KYRatioSchwarzian.schwarzian, h2, deriv_const]; norm_num

theorem IsImage.zero (h : IsImage Ψ) : Ψ 0 = 0 := by
  apply Subtype.ext
  ext v
  refine (h 0 id solves_zero v).trans ?_
  rw [schwarzian_id, mul_zero]; rfl

private theorem coef_le_pos (Q : reflectedSpace Γ) (z : ℂ) : ‖coef Q.val z‖ ≤ 2 * ‖Q‖ + 1 := (coef_le Q.val z).trans (le_add_of_nonneg_right zero_le_one)

private theorem two_pos_add (Q : reflectedSpace Γ) : 0 < 2 * ‖Q‖ + 1 := by positivity

/-- Each lower-plane evaluation of `Ψ` is holomorphic along complex
lines wherever the plane coefficient has supremum strictly below one. -/
theorem IsImage.differentiableOn (h : IsImage Ψ)
    (hFamily : AffineSolutionFamily) (v : Lower) (x w : reflectedSpace Γ) :
    DifferentiableOn ℂ (fun t : ℂ => reading Γ v (Ψ (x + t • w)))
      {t | SubunitCoefficient (x + t • w).val} := by
  obtain ⟨_, -, hfam⟩ := hFamily
  intro t₀ ht₀
  obtain ⟨m, hm, hBound⟩ : SubunitCoefficient (x + t₀ • w).val := ht₀
  obtain ⟨W, hW, -, hS, -⟩ := hfam (coef (x + t₀ • w).val) (coef w.val)
    m (2 * ‖w‖ + 1) (coef_measurable _) (coef_measurable _)
    hBound (coef_le_pos w) (fun z hz => coef_off _ hz) (fun z hz => coef_off _ hz) hm (two_pos_add w)
  have hR : 0 < (1 - m) / (2 * ‖w‖ + 1) := div_pos (sub_pos.mpr hm) (two_pos_add w)
  have ha : AnalyticAt ℂ (fun t => iterated (W t) v.val) (t₀ - t₀) := by
    rw [sub_self]; exact hS v.val v.property 0 (by change ‖(0 : ℂ)‖ < _; rwa [norm_zero])
  have hdiff : DifferentiableAt ℂ (fun t => ((v.val.im ^ 2 : ℝ) : ℂ) * iterated (W (t - t₀)) v.val) t₀ :=
    (DifferentiableAt.comp (f := fun t => t - t₀) t₀ ha.differentiableAt (differentiableAt_id.sub_const t₀)).const_mul _
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds t₀ hR] with t ht
  rw [mem_ball, dist_eq_norm] at ht
  obtain ⟨b, hb, hq⟩ := hW (t - t₀) ht
  refine h.read ⟨b, fun z => ?_, hq⟩ v
  have e1 := coef_add x.val w.val t₀ z
  have e2 := coef_add x.val w.val t z
  rw [hb]
  refine (congrArg (· + (t - t₀) * coef w.val z) e1).trans (Eq.trans ?_ e2.symm)
  ring

/-- The kernel integral of a coefficient. -/
theorem exists_pairing_of_upstream (hReproducing : ReproducingFormula) : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ (w : reflectedSpace Γ) (v : Lower),
    ∫ ζ in {ζ : ℂ | 0 < ζ.im}, coef w.val ζ / (ζ - v.val) ^ 4 = 1 / (2 * c₀) * recoverLinear w.val v.val := by
  obtain ⟨c₀, hc₀, hrep⟩ := hReproducing
  refine ⟨c₀, hc₀, fun w v => ?_⟩
  have hBound (z : ℂ) (hz : z.im < 0) : (2 * z.im) ^ 2 * ‖recoverLinear w.val z‖ ≤ 4 * ‖w.val‖ := by
    calc
      (2 * z.im) ^ 2 * ‖recoverLinear w.val z‖ =
          4 * (z.im ^ 2 * ‖recoverLinear w.val z‖) := by ring
      _ = 4 * ‖w.val ⟨z, hz⟩‖ := congrArg (4 * ·) (weight_recover w.val ⟨z, hz⟩)
      _ ≤ 4 * ‖w.val‖ := mul_le_mul_of_nonneg_left (w.val.norm_coe_le_norm _) (by norm_num)
  have h3 := hrep (recoverLinear w.val) (4 * ‖w.val‖)
    ((mem_reflectedSpace Γ w.val).mp w.property).1 hBound v.val v.property
  rw [← h3, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_im.measurable) fun ζ hζ => ?_
  rw [coef_reproducing w.val hζ]
  field_simp

/-- The derivative of `Ψ` at `0` is a nonzero multiple of the identity. -/
theorem exists_derivative (hFamily : AffineSolutionFamily)
    (hReproducing : ReproducingFormula) : ∃ c : ℂ, c ≠ 0 ∧ ∀ Ψ : reflectedSpace Γ → reflectedSpace Γ, IsImage Ψ → ∀ (v : Lower) (w : reflectedSpace Γ),
    HasDerivAt (fun t : ℂ => reading Γ v (Ψ (t • w))) (reading Γ v (c • w)) 0 := by
  obtain ⟨c₁, hc₁, hfam⟩ := hFamily
  obtain ⟨c₀, hc₀, hpair⟩ := exists_pairing_of_upstream (Γ := Γ) hReproducing
  refine ⟨c₁ / (2 * c₀), div_ne_zero hc₁ (mul_ne_zero two_ne_zero hc₀), fun Ψ h v w => ?_⟩
  obtain ⟨W, hW, -, -, hder⟩ := hfam (fun _ => 0) (coef w.val) 0 (2 * ‖w‖ + 1) measurable_const (coef_measurable _) (fun z => norm_zero.le)
    (coef_le_pos w) (fun _ _ => rfl) (fun z hz => coef_off _ hz) one_pos (two_pos_add w)
  have hR : 0 < (1 - 0) / (2 * ‖w‖ + 1) := div_pos (by norm_num) (two_pos_add w)
  have h2 := (hder (fun _ => rfl) v.val v.property).const_mul ((v.val.im ^ 2 : ℝ) : ℂ)
  have h7 : ((v.val.im ^ 2 : ℝ) : ℂ) * (c₁ * ∫ ζ in {ζ : ℂ | 0 < ζ.im}, coef w.val ζ / (ζ - v.val) ^ 4) = reading Γ v ((c₁ / (2 * c₀)) • w) := by
    have hy : ((v.val.im ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (weight_pos v).ne'
    rw [hpair, recover_at, map_smul, smul_eq_mul]
    change _ = c₁ / (2 * c₀) * w.val v
    generalize ((v.val.im ^ 2 : ℝ) : ℂ) = Y at hy ⊢
    field_simp
  rw [h7] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with t ht
  rw [mem_ball_zero_iff] at ht
  obtain ⟨b, hb, hq⟩ := hW t ht
  refine h.read ⟨b, fun z => ?_, hq⟩ v
  have e := coef_add 0 w.val t z
  have e0 : coef 0 z = 0 := by simp only [coef, map_zero, Pi.zero_apply, mul_zero]
  rw [zero_add, e0] at e
  exact (hb z).trans e.symm

/-- **Small Schwarzians.** Each small covariant quadratic `φ` is the Schwarzian of the normalized solution of a small element. -/
theorem exists_small_solution_of_upstream (hProjective : Projective) (hNehari : LowerNehari)
    (hFamily : AffineSolutionFamily) (hReproducing : ReproducingFormula)
    (B : Reference.BolzaWitness) {r : ℝ} (hr : 0 < r) : ∃ ε : ℝ, 0 < ε ∧ ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ Low →
    (∀ (g : B.geometry.group) (v : Lower), φ (deckEquiv (g : ℍ ≃ᵢ ℍ) v).val * mirrorDerivative (g : ℍ ≃ᵢ ℍ) v ^ 2 = φ v.val) →
    (∀ v : Lower, v.val.im ^ 2 * ‖φ v.val‖ ≤ ε) →
    ∃ (Q : reflectedSpace B.geometry.group) (g : ℂ → ℂ), ‖Q‖ < r ∧ Solves Q.val g ∧ ∀ v : Lower, S g v.val = φ v.val := by
  obtain ⟨Ψ, hI⟩ := exists_image_map_of_upstream hProjective hNehari B
  obtain ⟨c, hc, hder⟩ := exists_derivative (Γ := B.geometry.group) hFamily hReproducing
  have small {Q : reflectedSpace B.geometry.group} (h : ‖Q‖ < 1 / 4) : 2 * ‖Q.val‖ < 1 := by
    have : ‖Q.val‖ = ‖Q‖ := rfl
    rw [this]; linarith
  have hLines (v : Lower) (x w : reflectedSpace B.geometry.group) :
      DifferentiableOn ℂ (fun t : ℂ => reading B.geometry.group v (Ψ (x + t • w)))
        {t | ‖x + t • w‖ < 1 / 4} :=
    (hI.differentiableOn hFamily v x w).mono fun _ ht =>
      (subunitCoefficient_iff _).2 (small ht)
  obtain ⟨ε, hε, key⟩ := FieldInverse.exists_small_preimage (reading B.geometry.group) (C := 1) (D := 1) (Ψ := Ψ) (ρ := 1 / 4) (b := 3 / 2)
    (fun v Q => by rw [one_mul]; exact Q.val.norm_coe_le_norm v) one_pos
    (fun Q b hb h => by rw [one_mul]; exact (BoundedContinuousFunction.norm_le hb).mpr h) (by norm_num)
    (fun v Q hQ => by
      obtain ⟨g, hg⟩ := exists_solves (small hQ)
      rw [show reading _ v (Ψ Q) = _ from hI Q g hg v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hg.bound_of_upstream hNehari v) hI.zero hc hLines (hder Ψ hI)
    (lt_min hr (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨ε, hε, fun φ hφ hDeck hb => ?_⟩
  obtain ⟨P, hP, hv⟩ := exists_quadratic _ hφ hDeck hε.le hb
  obtain ⟨Q, hQ, e⟩ := key P hP
  obtain ⟨g, hg⟩ := exists_solves (small (hQ.trans_le (min_le_right _ _)))
  refine ⟨Q, g, hQ.trans_le (min_le_left _ _), hg, fun v => ?_⟩
  have h1 := hI Q g hg v
  rw [e, hv] at h1
  exact (mul_left_cancel₀ (ofReal_ne_zero.mpr (weight_pos v).ne') h1).symm

/-- **Part (c).** The same with a harmonic field `F`: its normalized solution `g` has the Schwarzian `φ` on the lower half-plane. -/
theorem exists_small_field_of_upstream (hProjective : Projective) (hNehari : LowerNehari)
    (hFamily : AffineSolutionFamily) (hReproducing : ReproducingFormula)
    (B : Reference.BolzaWitness) {r : ℝ} (hr : 0 < r) : ∃ ε : ℝ, 0 < ε ∧ ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ Low →
    (∀ (g : B.geometry.group) (v : Lower), φ (deckEquiv (g : ℍ ≃ᵢ ℍ) v).val * mirrorDerivative (g : ℍ ≃ᵢ ℍ) v ^ 2 = φ v.val) →
    (∀ v : Lower, v.val.im ^ 2 * ‖φ v.val‖ ≤ ε) →
    ∃ (F : WPNativeBeltramiComplex.fields B.geometry.rho) (g : ℂ → ℂ) (b : BeltramiCoeff),
      (∀ z, ‖QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F z‖ ≤ r) ∧ IsQCAnalytic g b ∧ g 0 = 0 ∧ g 1 = 1 ∧
      (∀ z, b.μ z = WPNativeUpperPlanarLInfinity.zeroExtend (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F) z) ∧
      EqOn (S g) φ Low := by
  obtain ⟨ε, hε, key⟩ := exists_small_solution_of_upstream hProjective hNehari hFamily hReproducing B (half_pos hr)
  refine ⟨ε, hε, fun φ hφ hDeck hb => ?_⟩
  obtain ⟨Q, g, hQ, ⟨b, hb, hq, h0, h1⟩, hS⟩ := key φ hφ hDeck hb
  obtain ⟨hol, cov⟩ := (mem_reflectedSpace _ Q.val).mp Q.property
  obtain ⟨F, hF, hle⟩ := QCReflectedQuadratic.exists_coverCoefficient B.geometry B.systoleInput (recoverLinear Q.val) hol cov ‖Q‖
    fun v => (weight_recover Q.val v).trans_le (Q.val.norm_coe_le_norm v)
  have hc (z : ℍ) : QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F z = coef Q.val z := by
    have hy : (((z : ℂ).im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
    rw [hF, coef, show recoverLinear Q.val (conj (z : ℂ)) = liftLinear Q.val (conj (z : ℂ)) / (((conj (z : ℂ)).im ^ 2 : ℝ) : ℂ) from rfl, conj_im]
    change (-2 : ℂ) * (((z : ℂ).im ^ 2 : ℝ) : ℂ) * _ = _
    push_cast
    field_simp
  refine ⟨F, g, b, fun z => (hle z).trans (by linarith), hq, h0, h1, fun z => ?_, fun v hv => hS ⟨v, hv⟩⟩
  rw [hb]
  by_cases hz : 0 < z.im
  · exact ((UpperHalfPlane.coe_injective.extend_apply _ _ (⟨z, hz⟩ : ℍ)).trans (hc ⟨z, hz⟩)).symm
  · rw [coef_off _ (not_lt.mp hz), WPNativeUpperPlanarLInfinity.zeroExtend, Function.extend_apply']
    rintro ⟨w, rfl⟩
    exact hz w.im_pos

/-- A normalized solution for an actual positive lift with sufficiently
small lower Schwarzian agrees below with a small harmonic solution. -/
theorem exists_field_of_lift_of_upstream (hProjective : Projective)
    (hLiftProjective : PositiveLiftProjective) (hNehari : LowerNehari)
    (hFamily : AffineSolutionFamily) (hReproducing : ReproducingFormula)
    (B : Reference.BolzaWitness) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Surface) (k : ℝ) (hk : 1 ≤ k)
      (f : (Reference.surface B).carrier ≃ₜ Y.carrier)
      (hf : IntrinsicBilipschitz (X := Reference.surface B) (Y := Y) k f)
      (U : ℍ ≃ₜ ℍ) (hU : PositiveLift k f U) (F₀ : ℂ → ℂ),
      IsQCAnalytic F₀ (beltramiCoeff hk hf hU) → F₀ 0 = 0 → F₀ 1 = 1 →
      DifferentiableOn ℂ F₀ Low → (∀ v : Lower, v.val.im ^ 2 * ‖S F₀ v.val‖ ≤ ε) →
      ∃ (F : WPNativeBeltramiComplex.fields B.geometry.rho) (g : ℂ → ℂ) (b : BeltramiCoeff),
        (∀ z, ‖QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F z‖ ≤ r) ∧
        IsQCAnalytic g b ∧ g 0 = 0 ∧ g 1 = 1 ∧
        (∀ z, b.μ z = WPNativeUpperPlanarLInfinity.zeroExtend
          (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F) z) ∧ EqOn F₀ g Low := by
  obtain ⟨ε, hε, key⟩ := exists_small_field_of_upstream hProjective hNehari hFamily hReproducing B hr
  refine ⟨ε, hε, fun Y k hk f hf U hU F₀ hF₀ h0 h1 hlow hN => ?_⟩
  have hInj : InjOn F₀ Low := (hF₀.1.1.homeomorph F₀).injective.injOn
  have hne : ∀ z ∈ Low, deriv F₀ z ≠ 0 := fun z hz =>
    HolomorphicDerivative.deriv_ne_zero_of_injOn low_open hlow hInj hz
  have hCov := QCComparisonSchwarzian.deck_covariance B.geometry F₀
    (hlow.analyticOnNhd low_open) (fun v => hne _ v.property)
    (hLiftProjective hk hf hU hF₀ h0 h1)
  obtain ⟨F, g, b, hF, hg, g0, g1, hb, hS⟩ :=
    key (S F₀) (schwarzian_differentiable hlow hne) hCov hN
  have hgl : DifferentiableOn ℂ g Low := differentiableOn_of_coefficient_zero hg low_open
    (Eventually.of_forall fun z hz => by
      rw [hb, WPNativeUpperPlanarLInfinity.zeroExtend, Function.extend_apply']
      rintro ⟨w, rfl⟩
      exact lt_asymm hz w.im_pos)
  have hi : -I ∈ Low := by
    change (-I).im < 0
    norm_num
  have hgn := HolomorphicDerivative.deriv_ne_zero_of_injOn low_open hgl
    (hg.1.1.homeomorph g).injective.injOn hi
  refine ⟨F, g, b, hF, hg, g0, g1, hb, ?_⟩
  exact QCPlanarSchwarzianReadout.eqOn_lower_of_same_schwarzian
    (hF₀.1.1.homeomorph F₀) (hg.1.1.homeomorph g) h0 h1 g0 g1
    (hlow.analyticOnNhd low_open) (hgl.analyticOnNhd low_open) (hne _ hi) hgn
    (fun z hz => (hS hz).symm)

end Bolza.PaperSkeleton.ThetaChart.SmallSchwarzian

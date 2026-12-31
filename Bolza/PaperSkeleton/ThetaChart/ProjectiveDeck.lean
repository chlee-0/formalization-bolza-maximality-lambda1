/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianMobius
import Bolza.PaperSkeleton.ThetaChart.MarkingReplacement
import Bolza.PaperSkeleton.ThetaChart.PositiveLiftSolution
import Bolza.PaperSkeleton.ThetaChart.QCAffineTransport
import Bolza.PaperSkeleton.ThetaChart.QCInversionTransport
import Bolza.WPNativeReflectedDeckAction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Projective equivariance of normalized solutions of deck-invariant coefficients.
The actual bounded coefficient is the one in `PositiveLiftSolution`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.ProjectiveDeck

open Complex Filter MeasureTheory Set Topology Model RiemannDynamics
open BoundaryAgreement (den_ne)
open MarkingReplacement (exists_real)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open WPNativeReflectedDeckAction (lowerExpression)
open WPNativeReflectedHarmonic (Lower)
open KYBall.KYSchwarzianMobius (mobius)
open QCAffineTransport (isQCAnalytic_comp_affine)
open QCInversionTransport (exists_isQCAnalytic_inversionTransport inversionTransport)
open scoped ComplexConjugate UpperHalfPlane

local notation "M" => BoundaryAgreement.real

/-- Two solutions of one equation differ by an affine map. -/
theorem affine_of_solution {f Φ : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (h0 : f 0 = 0) (h1 : f 1 = 1) (hΦ : IsQCAnalytic Φ b) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ z, Φ z = α * f z + β := by
  have hn : Φ 1 - Φ 0 ≠ 0 := sub_ne_zero.mpr fun e => one_ne_zero (hΦ.1.1.injective e)
  have key := (mrmt_unique_normalized b).unique
    (y₁ := fun z => (Φ 1 - Φ 0)⁻¹ * Φ z + -((Φ 1 - Φ 0)⁻¹ * Φ 0)) (y₂ := f)
    ⟨QCAffineTransport.IsQCAnalytic.affine_postcomp hΦ (inv_ne_zero hn) _, by ring, by
      rw [← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ hn]⟩ ⟨hf, h0, h1⟩
  refine ⟨Φ 1 - Φ 0, Φ 0, hn, fun z => ?_⟩
  have := congrFun key z
  rw [← this]
  field_simp
  ring

/-- An affine map of the plane keeps the sets of measure zero. -/
theorem ae_affine {p : ℂ → Prop} (h : ∀ᵐ z, p z) {r : ℝ} (hr : r ≠ 0) (x : ℂ) : ∀ᵐ z : ℂ, p ((r : ℂ) * z + x) := by
  have h1 : ∀ᵐ z : ℂ, p (z + x) := (measurePreserving_add_right volume x).quasiMeasurePreserving.ae h
  have h2 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hr).ae h1
  filter_upwards [h2] with z hz
  simpa only [real_smul] using hz

/-- **The projective relation.** `b` is invariant under the real Möbius map `γ`. Then `f ∘ γ = m ∘ f` with a complex Möbius map `m`, at each
point that is not the pole of `γ`. -/
theorem exists_mobius {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (h0 : f 0 = 0) (h1 : f 1 = 1) {p q r s : ℝ}
    (h : p * s - q * r = 1) (hinv : ∀ᵐ z : ℂ, b.μ (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = b.μ z * conj ((r : ℂ) * z + s) ^ 2) :
    ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧ ∀ z : ℂ, (r : ℂ) * z + s ≠ 0 → C * f z + D ≠ 0 ∧ f (M p q r s z) = mobius A B C D (f z) := by
  have hC : (p : ℂ) * s - q * r = 1 := by exact_mod_cast h
  by_cases hr : r = 0
  · subst hr
    have hs : s ≠ 0 := by rintro rfl; simp at h
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
    have hp : p ≠ 0 := by rintro rfl; simp at h
    have hps : ((p / s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (div_ne_zero hp hs)
    have hM (z : ℂ) : M p q 0 s z = ((p / s : ℝ) : ℂ) * z + q / s := by
      simp only [BoundaryAgreement.real, ofReal_zero, zero_mul, zero_add, add_div, mul_div_right_comm, ofReal_div]
    have hqc : IsQCAnalytic (f ∘ affineMap ((p / s : ℝ) : ℂ) (q / s)) b := by
      refine QCAffineTransport.IsQCAnalytic.congr_coeff (isQCAnalytic_comp_affine hf hps _) ?_
      filter_upwards [hinv] with z hz
      change b.μ (((p / s : ℝ) : ℂ) * z + q / s) * (conj ((p / s : ℝ) : ℂ) / ((p / s : ℝ) : ℂ)) = b.μ z
      rw [conj_ofReal, div_self hps, mul_one, ← hM]
      simp only [ofReal_zero, zero_mul, zero_add, conj_ofReal] at hz
      exact mul_right_cancel₀ (pow_ne_zero 2 hs') hz
    obtain ⟨α, β, hα, e⟩ := affine_of_solution hf h0 h1 hqc
    refine ⟨α, β, 0, 1, by simpa using hα, fun z _ => ⟨by simp, ?_⟩⟩
    rw [hM, mobius, zero_mul, zero_add, div_one, ← e z]
    rfl
  · have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero 2 hr)
    -- `γ z = p / r - 1 / (r² z + r s)`
    have hu (z : ℂ) : ((r ^ 2 : ℝ) : ℂ) * z + r * s = r * (r * z + s) := by push_cast; ring
    have hM (z : ℂ) (hz : (r : ℂ) * z + s ≠ 0) : M p q r s z = 1 * (-1 / (((r ^ 2 : ℝ) : ℂ) * z + r * s)) + p / r := by
      have key : ∀ X : ℂ, X ≠ 0 → (1 * (-1 / (r * X)) + p / r) * X = (p * X - 1) / r := by
        intro X hX
        field_simp
        ring
      rw [hu, BoundaryAgreement.real, div_eq_iff hz, key _ hz, eq_div_iff hr']
      linear_combination -hC
    let g := f ∘ affineMap 1 ((p : ℂ) / r)
    have hg : IsQCAnalytic g (QCAffineTransport.BeltramiCoeff.pullbackAffine b one_ne_zero ((p : ℂ) / r)) := isQCAnalytic_comp_affine hf one_ne_zero _
    obtain ⟨bG, -, hG, hGμ⟩ := exists_isQCAnalytic_inversionTransport hg
    let Φ := inversionTransport g ∘ affineMap ((r ^ 2 : ℝ) : ℂ) ((r : ℂ) * s)
    have hpole : ∀ᵐ z : ℂ, (r : ℂ) * z + s ≠ 0 := by
      have : ∀ᵐ z : ℂ, z ≠ -(s : ℂ) / r := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with z hz h'
      exact hz (by field_simp; linear_combination h')
    have hΦ : IsQCAnalytic Φ b := by
      refine QCAffineTransport.IsQCAnalytic.congr_coeff (isQCAnalytic_comp_affine hG hr2 _) ?_
      filter_upwards [hinv, hpole, ae_affine hGμ (pow_ne_zero 2 hr) ((r : ℂ) * s)] with z hz hz0 hz2
      change bG.μ (((r ^ 2 : ℝ) : ℂ) * z + r * s) * (conj ((r ^ 2 : ℝ) : ℂ) / ((r ^ 2 : ℝ) : ℂ)) = b.μ z
      rw [conj_ofReal, div_self hr2, mul_one]
      have e : (QCAffineTransport.BeltramiCoeff.pullbackAffine b one_ne_zero ((p : ℂ) / r)).μ (-1 / (((r ^ 2 : ℝ) : ℂ) * z + r * s)) = b.μ (M p q r s z) := by
        change b.μ (1 * (-1 / (((r ^ 2 : ℝ) : ℂ) * z + r * s)) + p / r) * (conj 1 / 1) = _
        rw [← hM z hz0, map_one, div_one, mul_one]
      rw [e, hu, map_mul, conj_ofReal] at hz2
      rw [hu]
      have hc : conj ((r : ℂ) * z + s) ≠ 0 := (map_ne_zero _).mpr hz0
      apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hr' hc))
      linear_combination hz2 + (r : ℂ) ^ 2 * hz
    obtain ⟨α, β, hα, e⟩ := affine_of_solution hf h0 h1 hΦ
    let t := f ((p : ℂ) / r)
    refine ⟨t * α, t * β + 1, α, β, ?_, fun z hz => ?_⟩
    · intro h'; apply hα; linear_combination -h'
    · have hw : ((r ^ 2 : ℝ) : ℂ) * z + r * s ≠ 0 := by rw [hu]; exact mul_ne_zero hr' hz
      have hne : f (M p q r s z) - t ≠ 0 := by
        refine sub_ne_zero.mpr fun he => ?_
        have := hf.1.1.injective he
        rw [hM z hz, one_mul, add_eq_right, div_eq_zero_iff] at this
        exact this.elim (by norm_num) hw
      have hv : (f (M p q r s z) - t)⁻¹ = α * f z + β := by
        rw [← e z]
        change _ = inversionTransport g (((r ^ 2 : ℝ) : ℂ) * z + r * s)
        rw [inversionTransport, if_neg hw]
        change _ = (f (1 * (-1 / (((r ^ 2 : ℝ) : ℂ) * z + r * s)) + p / r) - f (1 * 0 + p / r))⁻¹
        rw [← hM z hz, mul_zero, zero_add]
      have hd : α * f z + β ≠ 0 := hv ▸ inv_ne_zero hne
      refine ⟨hd, ?_⟩
      rw [mobius, eq_div_iff hd, ← hv]
      have : t * α * f z + (t * β + 1) = t * (f (M p q r s z) - t)⁻¹ + 1 := by rw [hv]; ring
      rw [this]
      field_simp
      ring

/-- The projective relation for an invariant coefficient. -/
theorem projective {X : Surface} {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hinv : ∀ (g : X.group) (p q r s : ℝ), p * s - q * r = 1 → (∀ z : ℍ, (((g : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = M p q r s z) →
      ∀ᵐ z : ℂ, b.μ (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = b.μ z * conj ((r : ℂ) * z + s) ^ 2)
    (g : X.group) (v : Lower) : ∃ a b c d : ℂ, c * f v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      (f ∘ lowerExpression (g : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ f) := by
  have hOpen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
  obtain ⟨p, q, r, s, h, hγ⟩ := exists_real X g
  obtain ⟨A, B, C, D, hdet, key⟩ := exists_mobius hf h0 h1 h (hinv g p q r s h hγ)
  have hlow {w : ℂ} (hw : w.im < 0) : (r : ℂ) * w + s ≠ 0 := by
    intro e
    have := congrArg conj e
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, map_zero] at this
    exact den_ne h (z := conj w) (by simpa using hw) this
  refine ⟨A, B, C, D, (key _ (hlow v.property)).1, hdet, ?_⟩
  filter_upwards [hOpen.mem_nhds v.property] with w hw
  have e : lowerExpression (g : ℍ ≃ᵢ ℍ) w = M p q r s w := by
    have hc : 0 < (conj w).im := by simpa using hw
    have := upperExpression_apply (g : ℍ ≃ᵢ ℍ) ⟨conj w, hc⟩
    change conj (upperExpression (g : ℍ ≃ᵢ ℍ) (conj w)) = _
    refine (congrArg conj (this.trans (hγ _))).trans ?_
    simp only [BoundaryAgreement.real, map_div₀, map_add, map_mul, conj_ofReal, conj_conj]
  rw [Function.comp_apply, Function.comp_apply, e]
  exact (key w (hlow hw)).2

open ThetaFamily.Dumbbell.DistortionMetric (IntrinsicBilipschitz)
open PositiveBall (PositiveLift)
open PositiveLiftSolution (beltramiCoeff beltramiCoeff_deck_covariant)

/-- The bounded coefficient of a positive lift has the projective deck
relation on each lower half-plane germ. -/
theorem positiveLift_projective {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) {F : ℂ → ℂ}
    (hF : IsQCAnalytic F (beltramiCoeff hk hf hU)) (h₀ : F 0 = 0) (h₁ : F 1 = 1)
    (γ : X.group) (v : Lower) :
    ∃ a b c d : ℂ, c * F v.val + d ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      (F ∘ lowerExpression (γ : ℍ ≃ᵢ ℍ)) =ᶠ[𝓝 v.val] (mobius a b c d ∘ F) := by
  refine projective hF h₀ h₁ ?_ γ v
  intro g a b c d h hγ
  have hFibre (z : ℍ) : Y.projection (U z) = Y.projection (U ((g : ℍ ≃ᵢ ℍ) z)) := by
    rw [hU.1 z, hU.1 ((g : ℍ ≃ᵢ ℍ) z)]
    exact congrArg f ((Straightening.Simplicity.projection_eq_iff_deck X _ _).mpr ⟨g, rfl⟩)
  obtain ⟨δ, hConj⟩ := MarkingReplacement.exists_deck Y U g hFibre
  obtain ⟨a', b', c', d', h', hδ⟩ := exists_real Y δ
  exact beltramiCoeff_deck_covariant hk hf hU hConj h h' hγ hδ

end Bolza.PaperSkeleton.ThetaChart.ProjectiveDeck

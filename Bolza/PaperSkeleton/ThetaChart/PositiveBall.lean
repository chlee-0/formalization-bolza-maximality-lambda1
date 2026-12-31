/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IsometricLift
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.PaperSkeleton.ThetaChart.MarkingSign
import Bolza.PaperSkeleton.ThetaChart.QCBeltramiStretch
import Bolza.ThetaFamily.Dumbbell.DistortionMetric
import Bolza.ThetaFamily.OrbitSurface.NativeTransport
import Bolza.ThetaFamily.Reflection

/-! Each marking in a comparison ball of ratio at most `√(7/5)` at a surface with a reflection
is, up to the reflection, a marking with an orientation-preserving lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.PositiveBall

open Set Model
open MarkingSign (LocalBound cross realDet_eq)
open ThetaFamily.Dumbbell.DistortionMetric (IntrinsicBilipschitz)
open ThetaFamily.Reflection (conjugation conjugation_coe conjugation_involutive)
open WPNativeBeltramiDifferential (realDet linearPart antiPart)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped Topology UpperHalfPlane

/-! ### The reflection of the surface -/

private theorem projection_reflect {X : Surface} (hX : ∀ g ∈ X.group, MulAut.conj conjugation g ∈ X.group) {z w : ℍ}
    (h : X.projection z = X.projection w) : X.projection (conjugation z) = X.projection (conjugation w) := by
  obtain ⟨g, rfl⟩ := (Straightening.Simplicity.projection_eq_iff_deck X z w).mp h
  refine (Straightening.Simplicity.projection_eq_iff_deck X _ _).mpr ⟨⟨_, hX _ g.2⟩, ?_⟩
  change conjugation ((g : ℍ ≃ᵢ ℍ) (conjugation.symm (conjugation z))) = _
  rw [conjugation.symm_apply_apply]

private theorem edist_reflect_le {X : Surface} (hX : ∀ g ∈ X.group, MulAut.conj conjugation g ∈ X.group) (z w : ℍ) :
    @edist X.carrier (intrinsicPseudoMetric X).toEDist (X.projection (conjugation z)) (X.projection (conjugation w)) ≤
      @edist X.carrier (intrinsicPseudoMetric X).toEDist (X.projection z) (X.projection w) := by
  rw [ThetaFamily.OrbitSurface.NativeTransport.projection_intrinsic_edist, ThetaFamily.OrbitSurface.NativeTransport.projection_intrinsic_edist]
  refine le_iInf fun g => (iInf_le _ (⟨_, hX _ g.2⟩ : X.group)).trans_eq ?_
  change edist (conjugation z) (conjugation ((g : ℍ ≃ᵢ ℍ) (conjugation.symm (conjugation w)))) = _
  rw [conjugation.symm_apply_apply, conjugation.edist_eq]

/-- If the reflection `z ↦ -conj z` normalizes the group, it is an isometry of the surface. -/
theorem exists_reflection (X : Surface) (hX : ∀ g ∈ X.group, MulAut.conj conjugation g ∈ X.group) :
    ∃ σ : X.carrier ≃ₜ X.carrier, @Isometry X.carrier X.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric X) σ ∧
      ∀ z, σ (X.projection z) = X.projection (conjugation z) := by
  have surj := projection_surjective X
  let s : X.carrier → X.carrier := fun x => X.projection (conjugation (surj x).choose)
  have hs : ∀ z, s (X.projection z) = X.projection (conjugation z) := fun z => projection_reflect hX (surj (X.projection z)).choose_spec
  have inv : Function.Involutive s := by
    intro x
    obtain ⟨z, rfl⟩ := surj x
    exact (congrArg s (hs z)).trans ((hs _).trans (congrArg X.projection (conjugation_involutive z)))
  have cont : Continuous s := by
    rw [((MetricPants.LiftedSides.projection_open X).isQuotientMap (ClosedGeodesicsLoops.projection_continuous X) surj).continuous_iff]
    have : s ∘ X.projection = X.projection ∘ conjugation := funext hs
    rw [this]
    exact (ClosedGeodesicsLoops.projection_continuous X).comp conjugation.continuous
  refine ⟨⟨inv.toPerm s, cont, cont⟩, fun x y => ?_, hs⟩
  obtain ⟨z, rfl⟩ := surj x
  obtain ⟨w, rfl⟩ := surj y
  change @edist X.carrier (intrinsicPseudoMetric X).toEDist (s (X.projection z)) (s (X.projection w)) = _
  rw [hs, hs]
  refine le_antisymm (edist_reflect_le hX z w) ?_
  have := edist_reflect_le hX (conjugation z) (conjugation w)
  rwa [conjugation_involutive, conjugation_involutive] at this

/-! ### Lifts -/

/-- `U` is a lift of `f`. At each point of differentiability it preserves the orientation and has the stretch bounds of the metric. -/
def PositiveLift {X Y : Surface} (k : ℝ) (f : X.carrier ≃ₜ Y.carrier) (U : ℍ ≃ₜ ℍ) : Prop :=
  (∀ z, Y.projection (U z) = f (X.projection z)) ∧
    ∀ (z : ℍ) (L : ℂ →L[ℝ] ℂ), HasFDerivAt (upperExpression U) L z → 0 < realDet L ∧
      ∀ v, (U z).im / z.im * ‖v‖ ≤ k * ‖L v‖ ∧ ‖L v‖ ≤ k * ((U z).im / z.im * ‖v‖)

/-- The Beltrami ratio of a positive lift. For `k ^ 2 ≤ 7 / 5` the bound is at most `1 / 6`. -/
theorem beltrami_le {X Y : Surface} {k : ℝ} (hk : 1 ≤ k) {f : X.carrier ≃ₜ Y.carrier} {U : ℍ ≃ₜ ℍ} (h : PositiveLift k f U) {z : ℍ}
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (upperExpression U) L z) : ‖antiPart L / linearPart L‖ ≤ (k ^ 2 - 1) / (k ^ 2 + 1) := by
  obtain ⟨hdet, hs⟩ := h.2 z L hL
  have k0 : 0 < k := by linarith
  refine QCBeltramiStretch.ratio_le_of_stretch L (m := (U z).im / z.im / k) (M := k * ((U z).im / z.im)) hdet (one_le_pow₀ hk) (le_of_eq ?_)
    fun v => ⟨?_, (hs v).2.trans_eq (mul_assoc _ _ _).symm⟩
  · field_simp
  · rw [div_mul_eq_mul_div, div_le_iff₀ k0, mul_comm ‖L v‖]
    exact (hs v).1

/-- A lift has the local bounds of the map of the surfaces. -/
theorem localBound_of_lift {X Y : Surface} {k : ℝ} (hk : 0 ≤ k) {f : X.carrier → Y.carrier} (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ → ℍ} (hU : Continuous U) (h : ∀ z, Y.projection (U z) = f (X.projection z)) : LocalBound k U := by
  intro z
  obtain ⟨r, hr, hX⟩ := ClosedGeodesicsLoops.projection_local_distance X z
  obtain ⟨s, hs, hY⟩ := ClosedGeodesicsLoops.projection_local_distance Y (U z)
  obtain ⟨t, ht, hUt⟩ := Metric.continuous_iff.mp hU z s hs
  refine ⟨min r t, lt_min hr ht, fun u hu v hv => ?_⟩
  have hu' := Metric.ball_subset_ball (min_le_left r t) hu
  have hv' := Metric.ball_subset_ball (min_le_left r t) hv
  have b := hf (X.projection u) (X.projection v)
  rw [hX u hu' v hv', ← h, ← h, hY _ (hUt u (hu.trans_le (min_le_right r t))) _ (hUt v (hv.trans_le (min_le_right r t))), edist_dist, edist_dist,
    ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hk, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk dist_nonneg),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk dist_nonneg)] at b
  exact b

private def reflect : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem reflect_apply (w : ℂ) : reflect w = -star w := rfl

private theorem realDet_reflect (L : ℂ →L[ℝ] ℂ) : realDet (L.comp reflect) = -realDet L := by
  have h1 : reflect 1 = -1 := by simp [reflect_apply]
  have h2 : reflect Complex.I = Complex.I := by simp [reflect_apply]
  rw [realDet_eq, realDet_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, map_neg]
  simp [cross]
  ring

/-- The derivative of a map from the derivative of its composition with the reflection. -/
private theorem hasFDerivAt_reflect {U : ℍ → ℍ} {z : ℍ} {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt (upperExpression fun w => U (conjugation w)) L z) :
    HasFDerivAt (upperExpression U) (L.comp reflect) (conjugation z : ℍ) := by
  have e : reflect (conjugation z : ℍ) = z := by rw [reflect_apply, conjugation_coe]; simp
  have h' : HasFDerivAt (upperExpression fun w => U (conjugation w)) L (reflect (conjugation z : ℍ)) := by rw [e]; exact h
  have hc := h'.comp ((conjugation z : ℍ) : ℂ) reflect.hasFDerivAt
  refine hc.congr_of_eventuallyEq ?_
  have pos : ∀ᶠ w : ℂ in 𝓝 ((conjugation z : ℍ) : ℂ), 0 < w.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (conjugation z).im_pos
  filter_upwards [pos] with w hw
  have e2 : reflect w = ((conjugation ⟨w, hw⟩ : ℍ) : ℂ) := by rw [reflect_apply, conjugation_coe]
  change upperExpression U ((⟨w, hw⟩ : ℍ) : ℂ) = upperExpression (fun w => U (conjugation w)) (reflect w)
  rw [e2, upperExpression_apply, upperExpression_apply, conjugation_involutive]

/-- **One of the two markings is positive.** `σ` is the reflection of `X`. -/
theorem positive_or_reflected {X Y : Surface} {k : ℝ} (hk : 1 ≤ k) (h2 : k ^ 2 < 7 / 5) {f : X.carrier ≃ₜ Y.carrier}
    (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f) (σ : X.carrier ≃ₜ X.carrier) (hσ : ∀ z, σ (X.projection z) = X.projection (conjugation z)) :
    (∃ U, PositiveLift k f U) ∨ ∃ U, PositiveLift k (σ.trans f) U := by
  obtain ⟨b, hb⟩ := projection_surjective Y (f (X.projection UpperHalfPlane.I))
  obtain ⟨U, -, hU, -⟩ := IsometricLift.exists_liftHomeomorph X Y f UpperHalfPlane.I b hb.symm
  have hl := localBound_of_lift (zero_le_one.trans hk) hf U.continuous hU
  have hl' : LocalBound k fun w => U (conjugation w) := by
    intro z
    obtain ⟨r, hr, h⟩ := hl (conjugation z)
    refine ⟨r, hr, fun u hu v hv => ?_⟩
    have := h (conjugation u) (by rwa [Metric.mem_ball, conjugation.dist_eq]) (conjugation v) (by rwa [Metric.mem_ball, conjugation.dist_eq])
    rwa [conjugation.dist_eq] at this
  rcases MarkingSign.orientation hk h2 hl with h | h
  · exact Or.inl ⟨U, hU, fun z L hL => ⟨h z L hL, MarkingSign.stretch hk hl hL⟩⟩
  · refine Or.inr ⟨conjugation.toHomeomorph.trans U, fun z => ?_, fun z L hL => ⟨?_, MarkingSign.stretch hk hl' hL⟩⟩
    · change Y.projection (U (conjugation z)) = f (σ (X.projection z))
      rw [hU, hσ]
    · have := h _ _ (hasFDerivAt_reflect hL)
      rw [realDet_reflect] at this
      linarith

end Bolza.PaperSkeleton.ThetaChart.PositiveBall

#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveBall.exists_reflection
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveBall.beltrami_le
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveBall.localBound_of_lift
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveBall.positive_or_reflected

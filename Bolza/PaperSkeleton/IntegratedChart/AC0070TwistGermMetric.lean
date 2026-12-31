/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric
import Bolza.PaperSkeleton.IntegratedChart.AC0070FermiDistance
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTwistRegularity
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBandArea

/-! The phase shear in the native distance of the developed bank. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric

open Set Filter Topology Model Theta ClosedGeodesics
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutCollarLift (signedRadius)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open AC0070FermiDistance (cosh_dist_fermi)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThinPartFermi (Plane lift)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartEdgePrimitive (phase)
open AC0070ThetaDistortionBankPlane (fixedBankPlane openBankPlane openBankPlane_isOpen)
open AC0070ThetaDistortionFermiFrame (liftedShear)
open AC0070ThetaDistortionTwistRegularity (fixedBankHomeomorph)
open AC0070ThetaDistortionReferenceBandArea (width_period)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070TwistMetric (angularShift shear_dist_le closed_half_dist_le)
open scoped UpperHalfPlane MatrixGroups

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem phase_pos : 0 < phase w :=
  (by norm_num : (0 : ℝ) < 0.5348).trans ReferenceTwistCalibration.phase_lower

/-- Simultaneously reversing the two radii, changing the angular sign
and moving the origin of the angle preserve the Fermi distance. -/
theorem signed_dist (ell c : ℝ) (r d : Bool) (x y : Plane) :
    dist (lift ell (signedRadius r x.1, c + angularSign d * x.2))
      (lift ell (signedRadius r y.1, c + angularSign d * y.2)) =
      dist (lift ell x) (lift ell y) := by
  apply Real.cosh_strictMonoOn.injOn
    (show dist (lift ell (signedRadius r x.1, c + angularSign d * x.2))
      (lift ell (signedRadius r y.1, c + angularSign d * y.2)) ∈ Ici (0 : ℝ) from dist_nonneg)
    (show dist (lift ell x) (lift ell y) ∈ Ici (0 : ℝ) from dist_nonneg)
  rcases x with ⟨r₁, t₁⟩
  rcases y with ⟨r₂, t₂⟩
  rw [cosh_dist_fermi, cosh_dist_fermi ell r₁ r₂ t₁ t₂]
  have hr : Real.cosh (signedRadius r r₁ - signedRadius r r₂) = Real.cosh (r₁ - r₂) := by
    cases r
    · rw [show signedRadius false r₁ - signedRadius false r₂ = -(r₁ - r₂) by
        simp only [signedRadius, Bool.false_eq_true, if_false]; ring, Real.cosh_neg]
    · rfl
  have ht : Real.cosh (ell * (c + angularSign d * t₁ - (c + angularSign d * t₂))) =
      Real.cosh (ell * (t₁ - t₂)) := by
    rw [show c + angularSign d * t₁ - (c + angularSign d * t₂) =
      angularSign d * (t₁ - t₂) by ring]
    cases d
    · simp [angularSign]
    · have hSign : angularSign true * (t₁ - t₂) = -(t₁ - t₂) := by
        change (-1 : ℝ) * (t₁ - t₂) = _
        exact neg_one_mul _
      rw [hSign, mul_neg, Real.cosh_neg]
  rw [hr, ht]
  cases r <;> simp [signedRadius]

/-- The period in the distance formula is that of the fixed cut. -/
theorem bank_dist (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (i : Fin 3) (x y : Plane) :
    dist (fixedBankPlane P i x) (fixedBankPlane P i y) =
      dist (lift (period K i) x) (lift (period K i) y) := by
  let g := cut.A.deck.element (cut.q i).val.1
  let A := nativeSL2 (cut.A.axis (cut.q i).val.1).matrix
  let v (q : Plane) := (signedRadius (cut.q i).val.2 q.1, cut.s i + angularSign (P.side₀ i) * q.2)
  change dist (A (lift (translationLength X.val g) (v x)))
    (A (lift (translationLength X.val g) (v y))) = _
  rw [A.dist_eq, show translationLength X.val g = period K i from width_period (cut := cut) hL i]
  exact signed_dist _ _ _ _ x y

/-- The clamped profile works on the whole developed bank, including the
outer edge. The opposite value of the shift gives the inverse estimate. -/
theorem supported_bank_dist (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (i : Fin 3) (a : ℝ) (x y : Plane) :
    let V (v : Plane) := (v.1, v.2 + angularShift (period K i) w a v.1)
    dist (fixedBankPlane P i (V x)) (fixedBankPlane P i (V y)) ≤
      (1 + Real.cosh w * (|a| / phase w)) * dist (fixedBankPlane P i x) (fixedBankPlane P i y) := by
  dsimp only
  rw [bank_dist P hL, bank_dist P hL]
  simpa only [Prod.mk.eta] using
    shear_dist_le (period_pos K i) phase_pos a x.1 y.1 x.2 y.2

set_option maxHeartbeats 2000000 in
/-- Apply the estimate on a single neighborhood where the chosen twist
lift has the canonical germ. Both placements and the target deck motion
are isometries, so no extra distortion factor is needed. -/
theorem local_dist_of_germ (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (p : Point) (i : Fin 3) (A B : ℍ ≃ᵢ ℍ) (T : ℍ ≃ₜ ℍ) (G : SL(2, ℝ))
    {q : Plane} (hq : q ∈ openBankPlane)
    (hg : (fun v => nativeSL2 G (T (A (fixedBankPlane P i v)))) =ᶠ[𝓝 q]
      fun v => B (fixedBankPlane P i (liftedShear (period K i) w (halfTwist p i) v))) :
    ∃ s ∈ 𝓝 (A (fixedBankPlane P i q)), ∀ z ∈ s, ∀ u ∈ s,
      dist (T z) (T u) ≤ (1 + Real.cosh w * (|halfTwist p i| / phase w)) * dist z u := by
  let f : Plane → ℍ := fixedBankPlane P i
  let V : Plane → Plane := liftedShear (period K i) w (halfTwist p i)
  let H : Plane ≃ₜ ℍ := (fixedBankHomeomorph P i).trans A.toHomeomorph
  let C : ℝ := 1 + Real.cosh w * (|halfTwist p i| / phase w)
  let E : Set Plane := {v | nativeSL2 G (T (H v)) = B (f (V v))}
  have hE : E ∈ 𝓝 q := hg
  have hNear : E ∩ openBankPlane ∈ 𝓝 q :=
    inter_mem hE (openBankPlane_isOpen.mem_nhds hq)
  have hImage : H '' (E ∩ openBankPlane) ∈ 𝓝 (H q) := H.isOpenMap.image_mem_nhds hNear
  change ∃ s ∈ 𝓝 (H q), ∀ z ∈ s, ∀ u ∈ s, dist (T z) (T u) ≤ C * dist z u
  refine ⟨H '' (E ∩ openBankPlane), hImage, ?_⟩
  rintro _ ⟨x, ⟨hx, hxOpen⟩, rfl⟩ _ ⟨y, ⟨hy, hyOpen⟩, rfl⟩
  have hxEq : nativeSL2 G (T (H x)) = B (f (V x)) := hx
  have hyEq : nativeSL2 G (T (H y)) = B (f (V y)) := hy
  have hxClosed : x.1 ∈ Icc 0 w := ⟨hxOpen.1.1.le, hxOpen.1.2.le⟩
  have hyClosed : y.1 ∈ Icc 0 w := ⟨hyOpen.1.1.le, hyOpen.1.2.le⟩
  have hLift : dist (lift (period K i) (V x)) (lift (period K i) (V y)) ≤
      C * dist (lift (period K i) x) (lift (period K i) y) := by
    simpa only [V, liftedShear, Prod.mk.eta] using
      closed_half_dist_le (period_pos K i) phase_pos (halfTwist p i) hxClosed hyClosed x.2 y.2
  have hBank : dist (f (V x)) (f (V y)) ≤ C * dist (f x) (f y) := by
    calc
      _ = dist (lift (period K i) (V x)) (lift (period K i) (V y)) :=
        bank_dist P hL i (V x) (V y)
      _ ≤ C * dist (lift (period K i) x) (lift (period K i) y) := hLift
      _ = _ := congrArg (C * ·) (bank_dist P hL i x y).symm
  calc
    dist (T (H x)) (T (H y)) =
        dist (nativeSL2 G (T (H x))) (nativeSL2 G (T (H y))) :=
      ((nativeSL2 G).dist_eq (T (H x)) (T (H y))).symm
    _ = dist (f (V x)) (f (V y)) := by rw [hxEq, hyEq, B.dist_eq]
    _ ≤ C * dist (f x) (f y) := hBank
    _ = C * dist (H x) (H y) := congrArg (C * ·) (A.dist_eq (f x) (f y)).symm

end Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric.signed_dist
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric.bank_dist
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric.supported_bank_dist
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric.local_dist_of_germ

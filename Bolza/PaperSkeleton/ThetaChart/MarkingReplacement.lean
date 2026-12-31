/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HolomorphicCoverAction
import Bolza.PaperSkeleton.ThetaChart.BoundaryAgreement
import Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout
import Bolza.PaperSkeleton.ThetaChart.ConformalFactor
import Bolza.WPNativeBeltramiDifferential
import Bolza.PaperSkeleton.ThetaChart.HolomorphicDerivative

/-! Replace the marking of a surface by the solution of another coefficient. The plane solutions
`f` (of the lift `U`) and `g` (of the harmonic marking `U₀`) agree on the lower half-plane. Then
`U ∘ f⁻¹ ∘ g` marks the same surface as `U`, with the coefficient of `U₀`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.MarkingReplacement

open Complex Filter Set Topology Model Reference BoundaryAgreement
open NativeMarkedReadout (CoverMarking)
open WPNativeBeltramiDifferential (antiPart linearPart realDet determinant)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped UpperHalfPlane

/-- `U` carries the fibres of `S` to the fibres of `Y`. -/
def Fibres (S Y : Surface) (U : ℍ ≃ₜ ℍ) : Prop := ∀ z w : ℍ, Y.projection (U z) = Y.projection (U w) ↔ S.projection z = S.projection w

/-- The upper half-plane as a set of the plane. -/
def up : Set ℂ := {z | 0 < z.im}

theorem up_open : IsOpen up := isOpen_lt continuous_const continuous_im

/-- The lift `U` read on the image of the plane solution `f`. -/
def factor (U : ℍ ≃ₜ ℍ) (f : ℂ ≃ₜ ℂ) : ℂ → ℂ := upperExpression U ∘ f.symm

/-- The inverse of `factor U f` on the upper half-plane. -/
def back (U : ℍ ≃ₜ ℍ) (f : ℂ ≃ₜ ℂ) (v : ℂ) : ℂ := f (U.symm (UpperHalfPlane.ofComplex v))

theorem factor_apply (U : ℍ ≃ₜ ℍ) (f : ℂ ≃ₜ ℂ) (z : ℍ) : factor U f (f z) = U z := by
  rw [factor, Function.comp_apply, f.symm_apply_apply, upperExpression_apply]

theorem back_apply (U : ℍ ≃ₜ ℍ) (f : ℂ ≃ₜ ℂ) (z : ℍ) : back U f z = f (U.symm z) := by
  rw [back, UpperHalfPlane.ofComplex_apply]

theorem back_differentiable {U : ℍ ≃ₜ ℍ} {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ (factor U f) (f '' up)) : DifferentiableOn ℂ (back U f) up := by
  intro v hv
  let z : ℍ := ⟨v, hv⟩
  have hop : IsOpen (f '' up) := f.isOpenMap _ up_open
  have hinj : InjOn (factor U f) (f '' up) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have := (factor_apply U f ⟨x, hx⟩).symm.trans (he.trans (factor_apply U f ⟨y, hy⟩))
    exact congrArg (fun p : ℍ => f p) (U.injective (UpperHalfPlane.ext this))
  have hb : back U f v = f (U.symm z) := back_apply U f z
  have hm : back U f v ∈ f '' up := hb ▸ mem_image_of_mem f (U.symm z).im_pos
  have hc : ContinuousAt (back U f) v := by
    have h1 : ContinuousAt (fun p : ℍ => f (U.symm p)) z :=
      (f.continuous.comp (UpperHalfPlane.continuous_coe.comp U.symm.continuous)).continuousAt
    have h2 : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) v := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hv).continuousAt
    have h3 : UpperHalfPlane.ofComplex v = z := UpperHalfPlane.ofComplex_apply z
    exact ContinuousAt.comp (f := fun w : ℂ => UpperHalfPlane.ofComplex w) (g := fun p : ℍ => f (U.symm p)) (by rw [h3]; exact h1) h2
  have hd := (hf.differentiableAt (hop.mem_nhds hm)).hasDerivAt
  refine (HasDerivAt.of_local_left_inverse hc hd (HolomorphicDerivative.deriv_ne_zero_of_injOn hop hf hinj hm) ?_).differentiableAt.differentiableWithinAt
  filter_upwards [up_open.mem_nhds hv] with y hy
  rw [back_apply U f ⟨y, hy⟩, factor_apply, U.apply_symm_apply]

/-- Uniqueness of lifts: a map that keeps the fibres is a deck map after the marking. -/
theorem exists_deck (Y : Surface) (V : ℍ ≃ₜ ℍ) (g : ℍ ≃ᵢ ℍ) (h : ∀ z, Y.projection (V z) = Y.projection (V (g z))) :
    ∃ d : Y.group, ∀ z, (d : ℍ ≃ᵢ ℍ) (V z) = V (g z) := by
  obtain ⟨d, hd⟩ := (Straightening.Simplicity.projection_eq_iff_deck Y _ _).mp (h UpperHalfPlane.I)
  refine ⟨d, congrFun ((ClosedGeodesicsLoops.projection_covering Y).eq_of_comp_eq (g₁ := fun z => (d : ℍ ≃ᵢ ℍ) (V z)) (g₂ := fun z => V (g z))
    ((d : ℍ ≃ᵢ ℍ).continuous.comp V.continuous) (V.continuous.comp g.continuous) ?_ UpperHalfPlane.I hd)⟩
  funext z
  exact ((Straightening.Simplicity.projection_eq_iff_deck Y _ _).mpr ⟨d, rfl⟩).symm.trans (h z)

theorem exists_real (X : Surface) (d : X.group) :
    ∃ a b c e : ℝ, a * e - b * c = 1 ∧ ∀ z : ℍ, (((d : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = BoundaryAgreement.real a b c e z := by
  obtain ⟨m, hm⟩ := X.orientation d
  refine ⟨m 0 0, m 0 1, m 1 0, m 1 1, ?_, fun z => ?_⟩
  · have := m.det_coe
    rwa [Matrix.det_fin_two] at this
  · rw [← hm, ThinPartUniformizingAction.nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl

/-- The plane solution conjugates each deck map to a holomorphic map of the upper image. -/
theorem exists_conjugate {S Y : Surface} {U : ℍ ≃ₜ ℍ} (hU : Fibres S Y U) {f : ℂ ≃ₜ ℂ} (hf : DifferentiableOn ℂ (factor U f) (f '' up))
    (γ : S.group) : ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (f '' up) ∧ ∀ z : ℍ, W (f z) = f ((γ : ℍ ≃ᵢ ℍ) z) := by
  obtain ⟨d, hd⟩ := exists_deck Y U γ fun z => (hU _ _).mpr ((Straightening.Simplicity.projection_eq_iff_deck S _ _).mpr ⟨γ, rfl⟩)
  obtain ⟨a, b, c, e, h1, hr⟩ := exists_real Y d
  have hP : MapsTo (factor U f) (f '' up) up := by
    rintro _ ⟨x, hx, rfl⟩
    rw [factor_apply U f ⟨x, hx⟩]; exact (U _).im_pos
  have hR : DifferentiableOn ℂ (BoundaryAgreement.real a b c e) up := fun z hz => by
    have hNum : DifferentiableAt ℂ (fun w : ℂ => (a : ℂ) * w + b) z :=
      ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) z).const_mul _).add_const _
    have hDen : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) * w + e) z :=
      ((differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) z).const_mul _).add_const _
    have hz' : 0 < z.im := hz
    exact (hNum.div hDen (den_ne h1 hz')).differentiableWithinAt
  have hRm : MapsTo (BoundaryAgreement.real a b c e) up up := fun z hz => by
    rw [← hr ⟨z, hz⟩]; exact ((d : ℍ ≃ᵢ ℍ) _).im_pos
  refine ⟨back U f ∘ BoundaryAgreement.real a b c e ∘ factor U f, (back_differentiable hf).comp (hR.comp hf hP) (hRm.comp hP), fun z => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, factor_apply, ← hr, back_apply, hd, U.symm_apply_apply]

/-- The change of the source from `g` to `f`. -/
def change (f g : ℂ ≃ₜ ℂ) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z) : ℍ ≃ₜ ℍ where
  toFun z := ⟨f.symm (g z), (upper_iff f g hfg _).mpr (by rw [g.symm_apply_apply]; exact z.im_pos)⟩
  invFun z := ⟨g.symm (f z), (upper_iff f g hfg _).mp (by rw [f.symm_apply_apply]; exact z.im_pos)⟩
  left_inv z := by apply UpperHalfPlane.ext; simp
  right_inv z := by apply UpperHalfPlane.ext; simp
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ((f.symm.continuous.comp g.continuous).comp UpperHalfPlane.continuous_coe)
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ((g.symm.continuous.comp f.continuous).comp UpperHalfPlane.continuous_coe)

theorem change_spec (f g : ℂ ≃ₜ ℂ) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z) (z : ℍ) : f (change f g hfg z) = g z := f.apply_symm_apply _

variable {S X Y : Surface} {U₀ U : ℍ ≃ₜ ℍ} {f g : ℂ ≃ₜ ℂ}

/-- The change of the source commutes with the deck maps of `S`. -/
theorem change_deck (h₀ : Fibres S X U₀) (h : Fibres S Y U) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z)
    (hf : DifferentiableOn ℂ (factor U f) (f '' up)) (hg : DifferentiableOn ℂ (factor U₀ g) (g '' up)) (γ : S.group) (z : ℍ) :
    change f g hfg ((γ : ℍ ≃ᵢ ℍ) z) = (γ : ℍ ≃ᵢ ℍ) (change f g hfg z) := by
  obtain ⟨W₁, d₁, e₁⟩ := exists_conjugate h hf γ
  obtain ⟨W₂, d₂, e₂⟩ := exists_conjugate h₀ hg γ
  obtain ⟨a, b, c, e, h1, hr⟩ := exists_real S γ
  have key := conjugate_eq f g hfg h1 d₁ d₂ (fun z hz => (e₁ ⟨z, hz⟩).trans (congrArg f (hr _))) (fun z hz => (e₂ ⟨z, hz⟩).trans (congrArg g (hr _)))
  apply UpperHalfPlane.ext
  apply f.injective
  rw [change_spec, ← e₂, ← e₁, change_spec]
  exact (key _ (change_spec f g hfg z ▸ mem_image_of_mem f (change f g hfg z).im_pos)).symm

/-- The replaced marking has the same fibres. -/
theorem fibres_replaced (h₀ : Fibres S X U₀) (h : Fibres S Y U) (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z)
    (hf : DifferentiableOn ℂ (factor U f) (f '' up)) (hg : DifferentiableOn ℂ (factor U₀ g) (g '' up)) :
    Fibres S Y ((change f g hfg).trans U) := by
  intro z w
  refine (h _ _).trans ?_
  rw [Straightening.Simplicity.projection_eq_iff_deck, Straightening.Simplicity.projection_eq_iff_deck]
  refine exists_congr fun γ => ?_
  have e := change_deck h₀ h hfg hf hg γ z
  exact ⟨fun k => (change f g hfg).injective (e.trans k), fun k => e.symm.trans (congrArg (change f g hfg) k)⟩

/-- The replaced marking is a holomorphic injective map after `U₀`. -/
theorem exists_holomorphic (hfg : ∀ z : ℂ, z.im ≤ 0 → f z = g z) (hf : DifferentiableOn ℂ (factor U f) (f '' up))
    (hg : DifferentiableOn ℂ (factor U₀ g) (g '' up)) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A up ∧ InjOn A up ∧ ∀ z : ℍ, (((change f g hfg).trans U) z : ℂ) = A (U₀ z) := by
  have hv (z : ℍ) : factor U f (back U₀ g z) = ((change f g hfg).trans U) (U₀.symm z) := by
    rw [back_apply, ← change_spec f g hfg, factor_apply]; rfl
  refine ⟨factor U f ∘ back U₀ g, hf.comp (back_differentiable hg) ?_, ?_, fun z => ?_⟩
  · intro v hv
    rw [back_apply U₀ g ⟨v, hv⟩, ← change_spec f g hfg]
    exact mem_image_of_mem f (change f g hfg _).im_pos
  · intro v hv' w hw he
    have := (hv ⟨v, hv'⟩).symm.trans (he.trans (hv ⟨w, hw⟩))
    exact congrArg UpperHalfPlane.coe (U₀.symm.injective (((change f g hfg).trans U).injective (UpperHalfPlane.ext this)))
  · rw [Function.comp_apply, hv, U₀.symm_apply_apply]

/-- A complex factor multiplies both parts of a real differential. -/
theorem parts_mul (m : ℂ) (L D : ℂ →L[ℝ] ℂ) (hD : ∀ v, D v = m * L v) :
    linearPart D = m * linearPart L ∧ antiPart D = m * antiPart L ∧ realDet D = normSq m * realDet L := by
  have h1 : linearPart D = m * linearPart L := by unfold linearPart; rw [hD, hD]; ring
  have h2 : antiPart D = m * antiPart L := by unfold antiPart; rw [hD, hD]; ring
  refine ⟨h1, h2, ?_⟩
  rw [determinant, determinant, h1, h2, normSq_mul, normSq_mul]; ring

/-- **Replacement of the marking.** `U₀` marks `X` with the coefficient of the harmonic field `F`. `U` carries the fibres of the reference
to the fibres of `Y`. Their plane solutions agree on the lower half-plane. Then `Y` has a marking with the coefficient of `F`. -/
theorem exists_coverMarking (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho} {X Y : GenusTwo} {U₀ U : ℍ ≃ₜ ℍ}
    (h₀ : CoverMarking B F X U₀)
    (h : ∀ z w : ℍ, Y.val.projection (U z) = Y.val.projection (U w) ↔ B.geometry.projection z = B.geometry.projection w)
    {f g : ℂ ≃ₜ ℂ} (hfg : EqOn f g {z : ℂ | z.im < 0}) (hf : DifferentiableOn ℂ (upperExpression U ∘ f.symm) (f '' {z | 0 < z.im}))
    (hg : DifferentiableOn ℂ (upperExpression U₀ ∘ g.symm) (g '' {z | 0 < z.im})) :
    ∃ V : ℍ ≃ₜ ℍ, CoverMarking B F Y V := by
  have hc := agree_closed f g hfg
  obtain ⟨A, hA, hinj, hV⟩ := exists_holomorphic hc hf hg
  let V := (change f g hc).trans U
  have hE (z : ℍ) : upperExpression V =ᶠ[𝓝 (z : ℂ)] A ∘ upperExpression U₀ := by
    filter_upwards [up_open.mem_nhds z.im_pos] with w hw
    have e1 := upperExpression_apply V ⟨w, hw⟩
    have e2 := upperExpression_apply U₀ ⟨w, hw⟩
    exact e1.trans ((hV _).trans (congrArg A e2.symm))
  have hAd (z : ℍ) : AnalyticAt ℂ A (upperExpression U₀ (z : ℂ)) := by
    rw [upperExpression_apply]
    exact hA.analyticAt (up_open.mem_nhds (U₀ z).im_pos)
  refine ⟨V, fun z => ?_, fun z => ?_, fibres_replaced (S := surface B) h₀.fibers h hc hf hg⟩
  · exact (((hAd z).restrictScalars (𝕜 := ℝ)).comp (h₀.analytic z)).congr (hE z).symm
  · have hd := ((hAd z).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (z : ℂ) (h₀.analytic z).differentiableAt.hasFDerivAt
    have hm : deriv A (upperExpression U₀ (z : ℂ)) ≠ 0 := by
      rw [upperExpression_apply]
      exact HolomorphicDerivative.deriv_ne_zero_of_injOn up_open hA hinj (U₀ z).im_pos
    obtain ⟨p1, p2, p3⟩ := parts_mul (deriv A (upperExpression U₀ (z : ℂ))) (fderiv ℝ (upperExpression U₀) (z : ℂ)) (fderiv ℝ (upperExpression V) (z : ℂ))
      (fun v => by rw [(hE z).fderiv_eq, hd.fderiv]; simp [mul_comm])
    obtain ⟨b1, b2⟩ := h₀.beltrami z
    dsimp only
    rw [p1, p2, p3]
    refine ⟨by rw [b1]; ring, mul_pos (normSq_pos.mpr hm) b2⟩

/-- The two surfaces have the same moduli point. -/
theorem moduliPoint_eq (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho} {X Y : GenusTwo} {U₀ U : ℍ ≃ₜ ℍ}
    (h₀ : CoverMarking B F X U₀)
    (h : ∀ z w : ℍ, Y.val.projection (U z) = Y.val.projection (U w) ↔ B.geometry.projection z = B.geometry.projection w)
    {f g : ℂ ≃ₜ ℂ} (hfg : EqOn f g {z : ℂ | z.im < 0}) (hf : DifferentiableOn ℂ (upperExpression U ∘ f.symm) (f '' {z | 0 < z.im}))
    (hg : DifferentiableOn ℂ (upperExpression U₀ ∘ g.symm) (g '' {z | 0 < z.im})) : moduliPoint Y = moduliPoint X := by
  obtain ⟨V, hV⟩ := exists_coverMarking B h₀ h hfg hf hg
  exact NativeMarkedReadout.moduliPoint_eq B hV h₀

/-- Real differentiability of class C¹ gives a local Lipschitz bound. -/
theorem lipschitz_of_analytic {P : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℝ P z) : ∃ C, ∃ s ∈ 𝓝 z, LipschitzOnWith C P s :=
  (h.contDiffAt (n := 1)).exists_lipschitzOnWith

/-- **Replacement of the marking, from the two Beltrami equations.** `f` solves the coefficient of the lift `U` on the upper half-plane, `g`
solves the coefficient of `F` there. The holomorphic factors are now a conclusion, not a premise. -/
theorem exists_coverMarking_of_solutions (B : BolzaWitness) {F : WPNativeBeltramiComplex.fields B.geometry.rho} {X Y : GenusTwo} {U₀ U : ℍ ≃ₜ ℍ}
    (h₀ : CoverMarking B F X U₀)
    (h : ∀ z w : ℍ, Y.val.projection (U z) = Y.val.projection (U w) ↔ B.geometry.projection z = B.geometry.projection w)
    (hLip : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression U) s)
    {f g : ℂ → ℂ} {b b₀ : RiemannDynamics.BeltramiCoeff} (hf : RiemannDynamics.IsQCAnalytic f b) (hg : RiemannDynamics.IsQCAnalytic g b₀)
    (hb : ∀ᵐ z : ℂ, 0 < z.im → antiPart (fderiv ℝ (upperExpression U) z) = b.μ z * linearPart (fderiv ℝ (upperExpression U) z))
    (hb₀ : ∀ᵐ z : ℂ, 0 < z.im → b₀.μ z = WPNativeUpperPlanarLInfinity.zeroExtend (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F) z)
    (hfg : EqOn f g {z : ℂ | z.im < 0}) : ∃ V : ℍ ≃ₜ ℍ, CoverMarking B F Y V := by
  have wirt (P : ℂ → ℂ) (z : ℂ) : RiemannDynamics.dz P z = linearPart (fderiv ℝ P z) ∧ RiemannDynamics.dzbar P z = antiPart (fderiv ℝ P z) := by
    constructor
    · unfold RiemannDynamics.dz linearPart; ring
    · unfold RiemannDynamics.dzbar antiPart; ring
  have h1 := ConformalFactor.differentiableOn_comp_inverse hf up_open (P := upperExpression U) (fun z hz => hLip ⟨z, hz⟩) (by
    filter_upwards [hb] with z hz hu
    rw [(wirt _ z).1, (wirt _ z).2]; exact hz hu)
  have h2 := ConformalFactor.differentiableOn_comp_inverse hg up_open (P := upperExpression U₀) (fun z hz => lipschitz_of_analytic (h₀.analytic ⟨z, hz⟩)) (by
    filter_upwards [hb₀] with z hz hu
    rw [(wirt _ z).1, (wirt _ z).2, hz hu]; exact (h₀.beltrami ⟨z, hu⟩).1)
  exact exists_coverMarking B h₀ h (f := hf.1.1.homeomorph f) (g := hg.1.1.homeomorph g) hfg h1 h2

end Bolza.PaperSkeleton.ThetaChart.MarkingReplacement

#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingReplacement.back_differentiable
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingReplacement.change_deck
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingReplacement.fibres_replaced
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingReplacement.exists_coverMarking
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingReplacement.moduliPoint_eq
#print axioms Bolza.PaperSkeleton.ThetaChart.MarkingReplacement.exists_coverMarking_of_solutions

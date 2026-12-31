/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCoherentLift

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceOrientation
open Topology Set Filter Bundle
open scoped UpperHalfPlane ContDiff Manifold Bundle
open ThinPartFermi ThinPartFermiCovering
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Two actual tangent vectors at the same source point, with their induced bundle topology. -/
abbrev TangentPair (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] :=
  {a : TangentBundle P M × TangentBundle P M // a.1.proj = a.2.proj}

/-- Evaluation on a same-basepoint pair, rather than continuity in arbitrary raw tangent coordinates. -/
def formEvaluation {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ) (a : TangentPair M) : ℝ :=
  Ω a.1.1.proj a.1.1.2 a.1.2.2

/-- The literal signed coordinate area of two real vectors. -/
def cross (v w : Plane) : ℝ := v.1*w.2-v.2*w.1

/-- An alternating bilinear form in two dimensions is determined by one actual coefficient. -/
theorem alternating_formula (B : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ) (hB : ∀ v, B v v = 0)
    (v w : Plane) : B v w = cross v w * B (1,0) (0,1) := by
  have h21 : B (0,1) (1,0) = -B (1,0) (0,1) := by
    have hh := hB ((1,0)+(0,1))
    simp only [map_add,LinearMap.add_apply,hB,zero_add,add_zero] at hh
    linarith
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  have hw : w = w.1 • (1,0) + w.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [hv,hw]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hB,h21]
  unfold cross
  ring

/-- A constant model tangent section is continuous in the actual tangent bundle. -/
theorem constant_section (v : Plane) :
    Continuous (fun p : Plane => (⟨p,v⟩ : TangentBundle P Plane)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id,?_⟩
  simpa only [trivializationAt_model_space_apply] using
    (continuousAt_const : ContinuousAt (fun _ : Plane => v) p)

section Source
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (f : Plane → M) (hf : ContMDiff P P ω f)
variable (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)

def pairAlong (v w : Plane) (p : Plane) : TangentPair M :=
  ⟨((⟨f p,mfderiv P P f p v⟩ : TangentBundle P M),
    (⟨f p,mfderiv P P f p w⟩ : TangentBundle P M)),rfl⟩

include hf in
theorem pairAlong_continuous (v w : Plane) : Continuous (pairAlong f v w) := by
  have hv := (hf.continuous_tangentMap (by simp)).comp (constant_section v)
  have hw := (hf.continuous_tangentMap (by simp)).comp (constant_section w)
  exact (hv.prodMk hw).subtype_mk _

/-- Pullback uses the original differential and actual original source bilinear form. -/
def pulledForm (p : Plane) : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  (Ω (f p)).compl₁₂ (mfderiv P P f p).toLinearMap (mfderiv P P f p).toLinearMap

def coefficient (p : Plane) : ℝ := pulledForm f Ω p (1,0) (0,1)

include hf in
theorem coefficient_continuous (hΩ : Continuous (formEvaluation Ω)) :
    Continuous (coefficient f Ω) :=
  hΩ.comp (pairAlong_continuous f hf (1,0) (0,1))

theorem pulled_alternating (hΩ : ∀ x v, Ω x v v = 0) (p v : Plane) :
    pulledForm f Ω p v v = 0 := hΩ _ _

/-- Surjective covering differentials and a nonzero source form derive nonvanishing, without a sign premise. -/
theorem coefficient_ne_zero (hΩ : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (hs : ∀ p, Function.Surjective (mfderiv P P f p)) (p : Plane) : coefficient f Ω p ≠ 0 := by
  intro hz
  apply hn (f p)
  ext v w
  obtain ⟨u,rfl⟩ := hs p v
  obtain ⟨t,rfl⟩ := hs p w
  have hh := alternating_formula (pulledForm f Ω p) (pulled_alternating f Ω hΩ p) u t
  change Ω (f p) (mfderiv P P f p u) (mfderiv P P f p t) = _ at hh
  rw [show pulledForm f Ω p (1,0) (0,1) = 0 from hz,mul_zero] at hh
  exact hh

end Source

/-- A continuous nonvanishing real function has the same strict sign at any two points of a connected space. -/
theorem coefficient_same_sign {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (a : X → ℝ) (ha : Continuous a) (hn : ∀ x, a x ≠ 0) (p q : X) : 0 < a p*a q := by
  rcases lt_or_gt_of_ne (hn p) with hp | hp <;> rcases lt_or_gt_of_ne (hn q) with hq | hq
  · exact mul_pos_of_neg_of_neg hp hq
  · obtain ⟨z,hz⟩ := intermediate_value_univ p q ha ⟨hp.le,hq.le⟩
    exact False.elim (hn z hz)
  · obtain ⟨z,hz⟩ := intermediate_value_univ q p ha ⟨hq.le,hp.le⟩
    exact False.elim (hn z hz)
  · exact mul_pos hp hq

/-- The actual derivative's signed two-by-two coordinate Jacobian. -/
def jacobian (d : Plane → Plane) (p : Plane) : ℝ :=
  cross (fderiv ℝ d p (1,0)) (fderiv ℝ d p (0,1))

theorem jacobian_matrix (d : Plane → Plane) (p : Plane) :
    jacobian d p = Matrix.det !![(fderiv ℝ d p (1,0)).1,(fderiv ℝ d p (0,1)).1;
      (fderiv ℝ d p (1,0)).2,(fderiv ℝ d p (0,1)).2] := by
  simp [jacobian,cross,Matrix.det_fin_two,mul_comm]

section Descent
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (f : Plane → M) (hf : ContMDiff P P ω f)
variable (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
variable (hΩ : ∀ x v, Ω x v v = 0)
variable (d : Plane → Plane) (hd : ContDiff ℝ ω d) (he : f ∘ d = f)
include hf hd he

theorem differential_equation (p v : Plane) :
    mfderiv P P f (d p) (fderiv ℝ d p v) = mfderiv P P f p v := by
  have hh := congrArg (fun g : Plane → M => mfderiv P P g p v) he
  rw [mfderiv_comp p (hf.mdifferentiable (by simp) _) (hd.contMDiff.mdifferentiable (by simp) p),
    mfderiv_eq_fderiv] at hh
  exact hh

include hΩ in
/-- Differentiating the literal projection equation gives the signed Jacobian law for the original form. -/
theorem coefficient_jacobian (p : Plane) :
    coefficient f Ω (d p) * jacobian d p = coefficient f Ω p := by
  have hh := alternating_formula (pulledForm f Ω (d p)) (pulled_alternating f Ω hΩ (d p))
    (fderiv ℝ d p (1,0)) (fderiv ℝ d p (0,1))
  change Ω (f (d p)) (mfderiv P P f (d p) (fderiv ℝ d p (1,0)))
      (mfderiv P P f (d p) (fderiv ℝ d p (0,1))) =
    jacobian d p * coefficient f Ω (d p) at hh
  rw [differential_equation f hf d hd he,differential_equation f hf d hd he,
    show f (d p) = f p from congrFun he p] at hh
  exact (mul_comm _ _).trans hh.symm

include hΩ in
/-- A genuine continuous nowhere-zero source two-form forces every covering symmetry to preserve orientation. -/
theorem jacobian_pos (hc : Continuous (formEvaluation Ω)) (hn : ∀ x, Ω x ≠ 0)
    (hs : ∀ p, Function.Surjective (mfderiv P P f p)) (p : Plane) : 0 < jacobian d p := by
  have hp := coefficient_same_sign (coefficient f Ω) (coefficient_continuous f hf Ω hc)
    (coefficient_ne_zero f Ω hΩ hn hs) p (d p)
  rw [← coefficient_jacobian f hf Ω hΩ d hd he p] at hp
  have hh : 0 < (coefficient f Ω (d p))^2 * jacobian d p := by nlinarith [hp]
  exact (mul_pos_iff.mp hh).resolve_right (by intro h; exact (not_lt_of_ge (sq_nonneg _)) h.1) |>.2

end Descent

section Deck
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)

def fermiDeck (g : deck pr) : Plane → Plane := fun p => inverse 1 (g • lift 1 p)

include sm in
theorem fermiDeck_analytic (g : deck pr) : ContDiff ℝ ω (fermiDeck pr g) := by
  exact contMDiff_iff_contDiff.mp ((inverse_analytic 1).comp
    ((ThinPartAnalyticDeck.deck_analytic pr sm g).comp (lift_analytic 1)))

theorem fermiDeck_projection (g : deck pr) : (pr ∘ lift 1) ∘ fermiDeck pr g = pr ∘ lift 1 := by
  funext p
  change pr (lift 1 (inverse 1 (g • lift 1 p))) = pr (lift 1 p)
  rw [inverse_right 1 (by norm_num)]
  exact deck.proj_smul g _

include sm in
theorem fermi_projection_surjective (p : Plane) :
    Function.Surjective (mfderiv P P (pr ∘ lift 1) p) := by
  have hf := (sm.mfderivToContinuousLinearEquiv (by simp) (lift 1 p)).surjective
  have hi := (liftTangent 1 p).surjective
  intro v
  obtain ⟨w,hw⟩ := hf v
  obtain ⟨u,hu⟩ := hi w
  refine ⟨u,?_⟩
  rw [mfderiv_comp p (sm.contMDiff.mdifferentiable (by simp) _) ((lift_analytic 1).mdifferentiable (by simp) p)]
  change mfderiv C P pr (lift 1 p) (liftTangent 1 p u) = v
  rw [hu]
  have hh := congrArg (fun L : TangentSpace C (lift 1 p) →L[ℝ] TangentSpace P (pr (lift 1 p)) => L w)
    (sm.mfderivToContinuousLinearEquiv_coe (by simp) (lift 1 p))
  exact hh.symm.trans hw

include sm in
/-- All actual deck maps have positive Jacobian in the fixed global Fermi atlas, from original source orientation data. -/
theorem deck_jacobian_pos
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (formEvaluation Ω)) (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (g : deck pr) (p : Plane) : 0 < jacobian (fermiDeck pr g) p := by
  exact jacobian_pos (pr ∘ lift 1) (sm.contMDiff.comp (lift_analytic 1)) Ω ha
    (fermiDeck pr g) (fermiDeck_analytic pr sm g) (fermiDeck_projection pr g) hc hn
    (fermi_projection_surjective pr sm) p

include sm in
/-- The entire constructed faithful native image inherits the derived orientation of the original deck maps. -/
theorem native_jacobian_pos [Bundle.RiemannianBundle (fun y : M => TangentSpace P y)]
    (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
        upperMetric z (realTangent z v) (realTangent z u))
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (formEvaluation Ω)) (ha : ∀ x v, Ω x v v = 0) (hn : ∀ x, Ω x ≠ 0)
    (g : ThinPartAnalyticDeck.nativeGroup pr sm hm) (p : Plane) :
    0 < jacobian (fun q => inverse 1 ((g : ℍ ≃ᵢ ℍ) (lift 1 q))) p := by
  rcases g with ⟨g,⟨k,rfl⟩⟩
  exact deck_jacobian_pos pr sm Ω hc ha hn k p

end Deck

/-- Actual alternating area on the real coordinate model. -/
def areaBilin : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ cross
    (by intros; simp [cross]; ring) (by intros; simp [cross]; ring)
    (by intros; simp [cross]; ring) (by intros; simp [cross]; ring)

/-- A genuine source form on the existing cyclic quotient, using its proved global tangent frame. -/
def cyclicForm (q : ThinPartFermiQuotient.Space 1) : TangentSpace P q →ₗ[ℝ] TangentSpace P q →ₗ[ℝ] ℝ :=
  areaBilin.compl₁₂ (ThinPartFermiTangent.globalCoordinates 1 q).toLinearMap
    (ThinPartFermiTangent.globalCoordinates 1 q).toLinearMap

theorem cyclic_alternating (q : ThinPartFermiQuotient.Space 1) (v : TangentSpace P q) :
    cyclicForm q v v = 0 := by
  change cross (ThinPartFermiTangent.globalCoordinates 1 q v) (ThinPartFermiTangent.globalCoordinates 1 q v) = 0
  unfold cross
  ring

theorem cyclic_nonzero (q : ThinPartFermiQuotient.Space 1) : cyclicForm q ≠ 0 := by
  intro hz
  have hh := congrArg (fun B : TangentSpace P q →ₗ[ℝ] TangentSpace P q →ₗ[ℝ] ℝ =>
    B ((ThinPartFermiTangent.globalCoordinates 1 q).symm (1,0))
      ((ThinPartFermiTangent.globalCoordinates 1 q).symm (0,1))) hz
  change cross (ThinPartFermiTangent.globalCoordinates 1 q ((ThinPartFermiTangent.globalCoordinates 1 q).symm (1,0)))
    (ThinPartFermiTangent.globalCoordinates 1 q ((ThinPartFermiTangent.globalCoordinates 1 q).symm (0,1))) = 0 at hh
  simp [cross] at hh

theorem cyclic_continuous : Continuous (formEvaluation cyclicForm) := by
  have h1 := (ThinPartFermiWeakGradient.tangentCoordinates_continuous 1).snd.comp
    (continuous_fst.comp (continuous_subtypeVal : Continuous (fun a : TangentPair (ThinPartFermiQuotient.Space 1) => a.1)))
  have h2 := (ThinPartFermiWeakGradient.tangentCoordinates_continuous 1).snd.comp
    (continuous_snd.comp (continuous_subtypeVal : Continuous (fun a : TangentPair (ThinPartFermiQuotient.Space 1) => a.1)))
  have hc := (h1.fst.mul h2.snd).sub (h1.snd.mul h2.fst)
  apply hc.congr
  intro a
  change cross (ThinPartFermiTangent.globalCoordinates 1 a.1.1.proj a.1.1.2)
    (ThinPartFermiTangent.globalCoordinates 1 a.1.2.proj a.1.2.2) =
    cross (ThinPartFermiTangent.globalCoordinates 1 a.1.1.proj a.1.1.2)
      (ThinPartFermiTangent.globalCoordinates 1 a.1.1.proj a.1.2.2)
  simp only [ThinPartFermiRiemannian.globalCoordinates_apply]

/-- The pulled original cyclic form has actual coefficient one at every point. -/
theorem cyclic_coefficient (p : Plane) :
    coefficient (ThinPartFermiTangent.parameter 1) cyclicForm p = 1 := by
  change cross (ThinPartFermiTangent.globalCoordinates 1 (ThinPartFermiTangent.parameter 1 p)
    (mfderiv P P (ThinPartFermiTangent.parameter 1) p (1,0)))
    (ThinPartFermiTangent.globalCoordinates 1 (ThinPartFermiTangent.parameter 1 p)
    (mfderiv P P (ThinPartFermiTangent.parameter 1) p (0,1))) = 1
  rw [ThinPartFermiTangent.parameter_differential,ThinPartFermiTangent.parameter_differential]
  norm_num [cross]

/-- A nonidentity analytic symmetry of the genuine cyclic source exercises the full form-based orientation proof. -/
theorem genuine_cyclic_orientation : ∃ d : Plane → Plane, d ≠ id ∧ ContDiff ℝ ω d ∧
    (ThinPartFermiTangent.parameter 1) ∘ d = ThinPartFermiTangent.parameter 1 ∧
    ∀ p, 0 < jacobian d p ∧ jacobian d p = 1 := by
  let d : Plane → Plane := fun p => p+(0,1)
  have hd : ContDiff ℝ ω d := contDiff_id.add contDiff_const
  have he : (ThinPartFermiTangent.parameter 1) ∘ d = ThinPartFermiTangent.parameter 1 := by
    funext p
    rcases p with ⟨r,t⟩
    change ThinPartFermiQuotient.quotientMap 1 (lift 1 (r+0,t+1)) =
      ThinPartFermiQuotient.quotientMap 1 (lift 1 (r,t))
    rw [add_zero,ThinPartFermiQuotient.lift_add]
    symm
    exact (ThinPartFermiQuotient.quotientMap_eq_iff 1 (by norm_num) _ _).mpr ⟨1,by simp only [Int.cast_one]⟩
  refine ⟨d,?_,hd,he,?_⟩
  · intro hh
    have hz := congrArg (fun f : Plane → Plane => (f (0,0)).2) hh
    norm_num [d] at hz
  · intro p
    refine ⟨jacobian_pos (ThinPartFermiTangent.parameter 1) (ThinPartFermiTangent.parameter_analytic 1)
      cyclicForm cyclic_alternating d hd he cyclic_continuous cyclic_nonzero
      (fun q => (ThinPartFermiTangent.parameter_differential_bijective 1 q).surjective) p,?_⟩
    have hh : fderiv ℝ d p = ContinuousLinearMap.id ℝ Plane :=
      ((hasFDerivAt_id p).add_const (0,1)).fderiv
    rw [jacobian,hh]
    norm_num [cross]

end Bolza.ThinPartSourceOrientation

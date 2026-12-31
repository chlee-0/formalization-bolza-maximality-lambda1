/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormPullback

/-! Almost-everywhere versions of the first-variation invariance and parity lemmas.

`FormPullback.form_invariant` and `FormPullback.form_zero_of_odd` take exact function
equalities `d (R u) = g.covector (d u)`. The actual complex gradient map D of the source H1
space is fixed only almost everywhere (`D u =ᵐ raw cover rho (V u)`). These versions take
the covector and parity laws almost everywhere for the SAME measure.

* `variation_congr_ae`: the variation integral depends only on the a.e. classes.
* `form_invariant_ae`: an a.e. covector law `d (R u) =ᵐ g.covector (d u)` gives
  `form (g.beltrami mu) (R u) (R v) = form mu u v`.
* `form_zero_of_odd_ae`: `g.beltrami mu =ᵐ -mu` and `g.covector (d u) =ᵐ -d u` give
  `form mu = 0`.

Generic. No actual `Change`, phase, covector law or Beltrami action is constructed here. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormPullbackAe
open Complex MeasureTheory
open Bolza.FormPullback

variable {X : Type*} [MeasurableSpace X]

theorem variation_congr_ae (vol : Measure X) (mu mu' a a' b b' : X → ℂ)
    (hmu : mu =ᵐ[vol] mu') (ha : a =ᵐ[vol] a') (hb : b =ᵐ[vol] b') :
    variation vol mu a b = variation vol mu' a' b' := by
  unfold variation
  congr 1
  apply integral_congr_ae
  filter_upwards [hmu, ha, hb] with x h1 h2 h3
  rw [h1, h2, h3]

theorem form_invariant_ae {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (g : Change vol) (d : V →ₗ[ℝ] (X → ℂ)) (R : V →ₗ[ℝ] V) (mu : X → ℂ)
    (hint : ∀ u v, Integrable (fun x => (mu x * d u x * d v x).re) vol)
    (hint' : ∀ u v, Integrable (fun x => (g.beltrami mu x * d u x * d v x).re) vol)
    (hd : ∀ u, d (R u) =ᵐ[vol] g.covector (d u)) (u v : V) :
    form vol d (g.beltrami mu) hint' (R u) (R v) = form vol d mu hint u v := by
  change variation vol (g.beltrami mu) (d (R u)) (d (R v)) =
    variation vol mu (d u) (d v)
  rw [variation_congr_ae vol _ _ _ _ _ _ (Filter.EventuallyEq.refl _ _) (hd u) (hd v)]
  exact variation_invariant g mu (d u) (d v)

theorem variation_neg (vol : Measure X) (mu a b : X → ℂ) :
    variation vol (-mu) (-a) (-b) = -variation vol mu a b := by
  unfold variation
  have h : (fun x => ((-mu) x * (-a) x * (-b) x).re) = fun x => -(mu x * a x * b x).re := by
    funext x
    simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg, neg_re]
  rw [h, integral_neg]
  ring

theorem form_zero_of_odd_ae {V : Type*} [AddCommGroup V] [Module ℝ V] {vol : Measure X}
    (g : Change vol) (d : V →ₗ[ℝ] (X → ℂ)) (mu : X → ℂ)
    (hint : ∀ u v, Integrable (fun x => (mu x * d u x * d v x).re) vol)
    (hmu : g.beltrami mu =ᵐ[vol] -mu) (hd : ∀ u, g.covector (d u) =ᵐ[vol] -d u) :
    form vol d mu hint = 0 := by
  ext u v
  change variation vol mu (d u) (d v) = 0
  have h1 := variation_invariant g mu (d u) (d v)
  rw [variation_congr_ae vol _ _ _ _ _ _ hmu (hd u) (hd v), variation_neg] at h1
  linarith

/-- Nonvacuous instance: the constant unit phase `I` on a Dirac measure, with the covector
law holding only almost everywhere (it fails off the support point). -/
theorem dirac_ae_model :
    let vol := Measure.dirac (0 : ℝ)
    let g := constantChange vol I (by norm_num [normSq]) false
    (fun x : ℝ => if x = 0 then g.covector (fun _ => 1) x else 5) =ᵐ[vol]
      g.covector (fun _ => 1) := by
  intro vol g
  show ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), _
  rw [ae_dirac_eq]
  simp

end Bolza.FormPullbackAe

#print axioms Bolza.FormPullbackAe.variation_congr_ae
#print axioms Bolza.FormPullbackAe.form_invariant_ae
#print axioms Bolza.FormPullbackAe.variation_neg
#print axioms Bolza.FormPullbackAe.form_zero_of_odd_ae
#print axioms Bolza.FormPullbackAe.dirac_ae_model

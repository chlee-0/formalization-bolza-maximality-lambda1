/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormPullback

/-! Generic conversions that feed `CharacterIdentityAe.character_premise_ae`.

* `covector_frame`: an a.e. covector law `d (R u) =ᵐ g.covector (d u)` and a frame law
  `R (F i) = c i • F (σ i)` give `g.covector (d (F i)) =ᵐ c i • d (F (σ i))`; with
  `covector_frame_one` for `c i = 1`. This is the step `AntipodalFrame` performs for the
  antipodal change, for EVERY change, frame and scalar law.
* `smul_ofReal`: `(r : ℂ) • f = r • f` for complex-valued functions.
* `beltrami_ae_of_eq`, `beltrami_ae_neg`: the exact Beltrami laws of the native changes
  (complex scalar `(r : ℂ)`) in the real-scalar a.e. form of `character_premise_ae`.

Generic. No native change, frame or bound is constructed here. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.CharacterPremiseLaws
open Complex MeasureTheory
open Bolza.FormPullback

variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

theorem covector_frame {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Change vol)
    (d : V →ₗ[ℝ] (X → ℂ)) (R : V →ₗ[ℝ] V) (hR : ∀ u, d (R u) =ᵐ[vol] g.covector (d u))
    (F : Fin 3 → V) (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3) (hF : ∀ i, R (F i) = c i • F (σ i))
    (i : Fin 3) : g.covector (d (F i)) =ᵐ[vol] c i • d (F (σ i)) := by
  have h := hR (F i)
  rw [hF i, map_smul] at h
  exact h.symm

theorem covector_frame_one {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Change vol)
    (d : V →ₗ[ℝ] (X → ℂ)) (R : V →ₗ[ℝ] V) (hR : ∀ u, d (R u) =ᵐ[vol] g.covector (d u))
    (F : Fin 3 → V) (σ : Fin 3 → Fin 3) (hF : ∀ i, R (F i) = F (σ i)) (i : Fin 3) :
    g.covector (d (F i)) =ᵐ[vol] d (F (σ i)) := by
  have h := hR (F i)
  rw [hF i] at h
  exact h.symm

theorem smul_ofReal (r : ℝ) (f : X → ℂ) : (r : ℂ) • f = r • f := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]

theorem beltrami_ae_of_eq (g : Change vol) (mu nu : X → ℂ) (r : ℝ)
    (h : g.beltrami mu = (r : ℂ) • nu) : g.beltrami mu =ᵐ[vol] r • nu := by
  rw [h, smul_ofReal]

theorem beltrami_ae_neg (g : Change vol) (mu nu : X → ℂ)
    (h : g.beltrami mu = ((-1 : ℝ) : ℂ) • nu) : g.beltrami mu =ᵐ[vol] -nu := by
  rw [h, smul_ofReal, neg_one_smul]

/-- Nonvacuous instance: the identity change on a Dirac measure with phase 1. -/
theorem identity_model :
    let vol := Measure.dirac (0 : ℝ)
    let g := constantChange vol 1 (by simp) false
    g.beltrami (fun _ => (1 : ℂ)) =ᵐ[vol] (1 : ℝ) • (fun _ => (1 : ℂ)) := by
  intro vol g
  refine beltrami_ae_of_eq g _ _ 1 ?_
  funext x
  simp [g, constantChange, Change.beltrami, twist]

end Bolza.CharacterPremiseLaws

#print axioms Bolza.CharacterPremiseLaws.covector_frame
#print axioms Bolza.CharacterPremiseLaws.covector_frame_one
#print axioms Bolza.CharacterPremiseLaws.smul_ofReal
#print axioms Bolza.CharacterPremiseLaws.beltrami_ae_of_eq
#print axioms Bolza.CharacterPremiseLaws.beltrami_ae_neg
#print axioms Bolza.CharacterPremiseLaws.identity_model

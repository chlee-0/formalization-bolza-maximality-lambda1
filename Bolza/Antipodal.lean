/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GlobalReflection

@[expose] public section
noncomputable section
namespace Bolza.Antipodal
open Complex Topology
open scoped ComplexConjugate
open GluedCurve

/-- The order of the actual lifts fixes all copy phases. -/
def antipodal : C(Space, Space) :=
  GlobalNegation.negation.comp (GlobalReciprocal.reciprocal.comp GlobalReflection.reflection)

/-- Actual polynomial, real anti-linear map between the opposite affine copies. -/
def ambient (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  GlobalNegation.ambient (!i) (GlobalReciprocal.ambientReciprocal i (GlobalReflection.ambient i p))

def affine (i : Bool) (p : Affine) : Affine :=
  GlobalNegation.affine (!i) (if i then GlobalReflection.affine i p else
    GlobalReciprocal.flip (GlobalReflection.affine i p))

theorem affine_val (i : Bool) (p : Affine) : (affine i p).val = ambient i p.val := by
  cases i <;> rfl

theorem restriction (i : Bool) (p : Affine) :
    antipodal (inclusion i p) = inclusion (!i) (affine i p) := by
  change GlobalNegation.negation (GlobalReciprocal.reciprocal
    (GlobalReflection.reflection (inclusion i p))) = _
  rw [GlobalReflection.restriction]
  cases i
  · rw [GlobalReciprocal.restriction_first, GlobalNegation.restriction]; rfl
  · rw [GlobalReciprocal.restriction_second, GlobalNegation.restriction]; rfl

/-- First copy has +i, second copy -i after tangent conjugation. -/
theorem ambient_formula (i : Bool) (p : ℂ × ℂ) :
    ambient i p = (-conj p.1, (if i then -I else I) * conj p.2) := by
  cases i <;> simp [ambient, GlobalNegation.ambient, GlobalNegation.phase,
    GlobalReciprocal.ambientReciprocal, GlobalReciprocal.ambientFlip, GlobalReflection.ambient]

theorem affine_square (i : Bool) (p : Affine) :
    affine (!i) (affine i p) = GlobalReciprocal.flip p := by
  apply Subtype.ext
  rw [affine_val, affine_val, ambient_formula, ambient_formula]
  cases i <;> simp [GlobalReciprocal.flip, map_mul, ← mul_assoc, I_mul_I]

/-- The local representative is an actual real continuous-linear map. -/
def ambientLinear (i : Bool) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) where
  toFun := ambient i
  map_add' p q := by
    cases i <;> ext <;> simp [ambient_formula, map_add, mul_add, add_comm]
  map_smul' r p := by
    cases i <;> ext <;> simp [ambient_formula, Complex.real_smul, mul_assoc, mul_left_comm]
  cont := by
    have h : ambient i = (fun p : ℂ × ℂ =>
      (-conj p.1, (if i then -I else I) * conj p.2)) := funext (ambient_formula i)
    rw [h]
    exact (Complex.continuous_conj.comp continuous_fst).neg.prodMk
      (continuous_const.mul (Complex.continuous_conj.comp continuous_snd))

theorem ambient_derivative (i : Bool) (p : ℂ × ℂ) :
    HasFDerivAt (ambient i) (ambientLinear i) p := (ambientLinear i).hasFDerivAt

/-- The antipodal sphere involution lifts to order four, with deck square. -/
theorem square (p : Space) : antipodal (antipodal p) = GlobalReciprocal.hyperelliptic p := by
  obtain ⟨i,a,rfl⟩ := inclusion_cover p
  rw [restriction, restriction, affine_square, Bool.not_not, GlobalReciprocal.square_restriction]

theorem fourth (p : Space) : antipodal (antipodal (antipodal (antipodal p))) = p := by
  rw [square, square]
  exact GlobalReciprocal.fourth p

def homeomorph : Space ≃ₜ Space where
  toFun := antipodal
  invFun := fun p => antipodal (antipodal (antipodal p))
  left_inv := fourth
  right_inv := fourth
  continuous_toFun := antipodal.continuous
  continuous_invFun := antipodal.continuous.comp (antipodal.continuous.comp antipodal.continuous)

theorem square_ne_identity : ∃ p : Space, antipodal (antipodal p) ≠ p := by
  obtain ⟨p,hp⟩ := GlobalReciprocal.square_ne_identity
  exact ⟨p, by rwa [square]⟩

/-- Literal antipodal action on the actual marked sphere, including infinity. -/
theorem sphere_action (p : Space) :
    (SphereMarking.surface (antipodal p) : SphereMarking.Ambient) = -SphereMarking.surface p := by
  change (SphereMarking.surface (GlobalNegation.negation (GlobalReciprocal.reciprocal
    (GlobalReflection.reflection p))) : SphereMarking.Ambient) = _
  rw [SphereGeneratorAction.negation_surface, SphereGeneratorAction.reciprocal_surface,
    GlobalReflection.sphere_surface]
  ext j
  fin_cases j <;> simp [SphereGeneratorAction.ambient, GlobalReflection.sphereAmbient]

/-- The regular quadratic representatives include branch tangents; all three
real source columns are odd under this anti-linear action. -/
theorem regularSource_action (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    GlobalReciprocal.regularSource n (!i) (ambient i p) (ambient i u) (ambient i v) =
      -conj (GlobalReciprocal.regularSource n i p u v) := by
  unfold ambient
  rw [GlobalNegation.regularSource_action, GlobalReciprocal.regularSource_reciprocal,
    GlobalReflection.regularSource_action]
  fin_cases n <;> norm_num [Octahedral.charX, Octahedral.charZ, GlobalReflection.sign]

/-- Tangent arguments are the actual real derivatives of the copy representatives. -/
theorem regularSource_derivative (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    GlobalReciprocal.regularSource n (!i) (ambient i p) (ambientLinear i u) (ambientLinear i v) =
      -conj (GlobalReciprocal.regularSource n i p u v) := regularSource_action n i p u v

/-- Coefficients of arbitrary quadratic combinations, before Beltrami conjugation. -/
def coefficientAction (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun n => -conj (z n)

theorem combination_action (z : Fin 3 → ℂ) (i : Bool) (p u v : ℂ × ℂ) :
    (∑ n : Fin 3, z n * GlobalReciprocal.regularSource n (!i)
      (ambient i p) (ambient i u) (ambient i v)) =
    conj (∑ n : Fin 3, coefficientAction z n * GlobalReciprocal.regularSource n i p u v) := by
  simp only [regularSource_action, map_sum, map_mul, coefficientAction, map_neg, conj_conj]
  congr 1
  funext n
  ring

theorem coefficientAction_square (z : Fin 3 → ℂ) : coefficientAction (coefficientAction z) = z := by
  funext n
  simp [coefficientAction]

/-- Real and imaginary source triples have opposite antipodal parity. -/
theorem real_imaginary_action (t : Fin 3 → ℝ) :
    coefficientAction (fun n => (t n : ℂ)) = (fun n => -(t n : ℂ)) ∧
    coefficientAction (fun n => I * (t n : ℂ)) = (fun n => I * (t n : ℂ)) := by
  constructor <;> funext n <;> simp [coefficientAction]

/-- All existing finite invariant scalar envelopes are even under the actual lift. -/
theorem trial_invariant {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c : J → Fin 2) (p : Space) :
    GlobalTrial.trial s coef a b c (antipodal p) = GlobalTrial.trial s coef a b c p := by
  change GlobalTrial.trial s coef a b c (GlobalNegation.negation
    (GlobalReciprocal.reciprocal (GlobalReflection.reflection p))) = _
  rw [show (GlobalNegation.negation : Space → Space) =
      GeneratorTransport.Generator.homeomorph .negation from rfl,
    SphereGeneratorAction.actual_trial_invariant]
  rw [show (GlobalReciprocal.reciprocal : Space → Space) =
      GeneratorTransport.Generator.homeomorph .reciprocal from rfl,
    SphereGeneratorAction.actual_trial_invariant, GlobalReflection.actual_trial_invariant]

end Bolza.Antipodal

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.VectorTrial

@[expose] public section
noncomputable section
namespace Bolza.EquivariantTrial
open Topology
open scoped ENNReal
open GluedCurve

/-- Literal axial term of the equivariant trial: the two branch factors
are retained separately, with no numerical coefficient or regularity assumption. -/
def component (a b : ℕ) (c d : Fin 2) (x y z : ℝ) : ℝ :=
  z ^ (2*a+1) * (x^2*y^2)^b * Real.sqrt (1-z^2)^(c : ℕ) *
    (Real.sqrt (1-x^2)*Real.sqrt (1-y^2))^(d : ℕ)

def basis (a b : ℕ) (c d : Fin 2) (v : Octahedral.Triple) : Octahedral.Triple :=
  ![component a b c d (v 1) (v 2) (v 0),
    component a b c d (v 2) (v 0) (v 1),
    component a b c d (v 0) (v 1) (v 2)]

theorem component_signs (a b : ℕ) (c d : Fin 2) (x y z : ℝ) :
    component a b c d (-x) y z = component a b c d x y z ∧
    component a b c d x (-y) z = component a b c d x y z ∧
    component a b c d x y (-z) = -component a b c d x y z := by
  simp [component, pow_add, pow_mul, mul_assoc]

/-- Every literal axial term transforms by the actual checked generator matrix. -/
theorem basis_generator (a b : ℕ) (c d : Fin 2)
    (g : GeneratorTransport.Generator) (v : Octahedral.Triple) :
    basis a b c d (Matrix.mulVec (SphereGeneratorAction.matrix g) v) =
      Matrix.mulVec (SphereGeneratorAction.matrix g) (basis a b c d v) := by
  cases g <;> ext n <;> fin_cases n <;>
    simp [basis, SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ,
      Octahedral.cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, component_signs]

theorem basis_reflection (a b : ℕ) (c d : Fin 2) (v : Octahedral.Triple) :
    basis a b c d ![v 0,v 1,-v 2] =
      ![basis a b c d v 0,basis a b c d v 1,-basis a b c d v 2] := by
  ext n
  fin_cases n <;> simp [basis, component_signs]

theorem basis_antipodal (a b : ℕ) (c d : Fin 2) (v : Octahedral.Triple) :
    basis a b c d (-v) = -basis a b c d v := by
  ext n
  fin_cases n <;> simp [basis, component_signs]

/-- Actual continuous curve trial triple with the exact component-specific
polynomials and branch factors; coefficients remain arbitrary. -/
def trial {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (p : Space) : Octahedral.Triple :=
  fun n => ∑ j ∈ s, coef j * basis (a j) (b j) (c j) (d j) (SphereGeneratorAction.coordinates p) n

theorem continuous_trial {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (n : Fin 3) : Continuous (fun p => trial s coef a b c d p n) := by
  have h (i j k : Fin 3) (r : J) : Continuous (fun p =>
      component (a r) (b r) (c r) (d r) (SphereGeneratorAction.coordinates p i)
        (SphereGeneratorAction.coordinates p j) (SphereGeneratorAction.coordinates p k)) := by
    have hi := VectorTrial.coordinate_continuous i
    have hj := VectorTrial.coordinate_continuous j
    have hk := VectorTrial.coordinate_continuous k
    exact ((((hk.pow _).mul (((hi.pow 2).mul (hj.pow 2)).pow _)).mul
      ((Real.continuous_sqrt.comp (continuous_const.sub (hk.pow 2))).pow _)).mul
      (((Real.continuous_sqrt.comp (continuous_const.sub (hi.pow 2))).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (hj.pow 2)))).pow _))
  apply continuous_finsetSum _
  intro j hj
  apply continuous_const.mul
  fin_cases n <;> exact h _ _ _ j

theorem generator_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (g : GeneratorTransport.Generator) (p : Space) :
    trial s coef a b c d (g.homeomorph p) =
      Matrix.mulVec (SphereGeneratorAction.matrix g) (trial s coef a b c d p) := by
  unfold trial
  rw [SphereGeneratorAction.coordinate_matrix]
  simp only [basis_generator]
  cases g <;> ext n <;> fin_cases n <;>
    simp [SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.sum_neg_distrib, mul_neg]

theorem reflection_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (p : Space) :
    trial s coef a b c d (GlobalReflection.reflection p) =
      ![trial s coef a b c d p 0,trial s coef a b c d p 1,-trial s coef a b c d p 2] := by
  have hc : SphereGeneratorAction.coordinates (GlobalReflection.reflection p) =
      ![SphereGeneratorAction.coordinates p 0,SphereGeneratorAction.coordinates p 1,
        -SphereGeneratorAction.coordinates p 2] := by
    unfold SphereGeneratorAction.coordinates
    rw [GlobalReflection.sphere_surface]
    rfl
  unfold trial
  rw [hc]
  simp only [basis_reflection]
  ext n
  fin_cases n <;> simp [Finset.sum_neg_distrib, mul_neg]

theorem antipodal_action {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (p : Space) :
    trial s coef a b c d (Antipodal.antipodal p) = -trial s coef a b c d p := by
  have hc : SphereGeneratorAction.coordinates (Antipodal.antipodal p) =
      -SphereGeneratorAction.coordinates p := by
    unfold SphereGeneratorAction.coordinates
    rw [Antipodal.sphere_action]
    ext n
    fin_cases n <;> simp
  unfold trial
  rw [hc]
  ext n
  simp only [basis_antipodal, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- These actual scalar components descend through the hyperelliptic quotient. -/
theorem deck_invariant {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (p : Space) :
    trial s coef a b c d (GlobalReciprocal.hyperelliptic p) = trial s coef a b c d p := by
  rw [← Antipodal.square, antipodal_action, antipodal_action, neg_neg]

/-- Products of any two actual components, with independently chosen
coefficients, are antipodally even as required before a Sym² parity bridge. -/
theorem product_even {J : Type*} (s : Finset J) (u v : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (n m : Fin 3) (p : Space) :
    trial s u a b c d (Antipodal.antipodal p) n * trial s v a b c d (Antipodal.antipodal p) m =
      trial s u a b c d p n * trial s v a b c d p m := by
  rw [antipodal_action, antipodal_action]
  simp

/-- Finite specified surface measures give actual L2/L4 (and all finite Lp)
inputs, without asserting membership in a strong Laplace domain. -/
theorem values_memLp {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (n : Fin 3)
    (vol : MeasureTheory.Measure Space) [MeasureTheory.IsFiniteMeasure vol]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    MeasureTheory.MemLp (fun p => trial s coef a b c d p n) r vol :=
  ContinuousMap.memLp (p := r) (μ := vol) ℝ
    ⟨_, continuous_trial s coef a b c d n⟩

/-- Under the specified actual lift invariance, these literal odd trials have
zero mean. No physical area measure is supplied by the statement. -/
theorem mean_zero {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (n : Fin 3)
    (vol : MeasureTheory.Measure Space)
    (hv : MeasureTheory.MeasurePreserving Antipodal.antipodal vol vol) :
    (∫ p, trial s coef a b c d p n ∂vol) = 0 := by
  have hv' : MeasureTheory.MeasurePreserving Antipodal.homeomorph.toMeasurableEquiv vol vol := hv
  have h := hv'.integral_comp' (fun p => trial s coef a b c d p n)
  have he : (fun p => trial s coef a b c d (Antipodal.homeomorph.toMeasurableEquiv p) n) =
      (fun p => -trial s coef a b c d p n) := by
    funext p
    exact congrArg (fun v : Octahedral.Triple => v n) (antipodal_action s coef a b c d p)
  rw [he, MeasureTheory.integral_neg] at h
  linarith

/-- Literal branch/infinity witness for the exact family with no branch factor. -/
theorem infinity_model :
    trial (Finset.univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 2)) infinity = ![-1,0,0] := by
  ext n
  fin_cases n <;> norm_num [trial, basis, component, SphereGeneratorAction.coordinates,
    SphereMarking.surface_infinity, SphereMarking.axis]

end Bolza.EquivariantTrial

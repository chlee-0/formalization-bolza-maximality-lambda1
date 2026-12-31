/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0PrimitiveCompleteness
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PrimitiveLinear
open H0QuadraticSectionsPrepared H0PrimitiveCompleteness CurveAtlas

/-- Transport actual primitive coordinates; coefficient compatibility is proved below. -/
instance primitiveAddCommGroup : AddCommGroup QuadraticSection :=
  coordinateEquiv.symm.addCommGroup

instance primitiveModule : Module ℂ QuadraticSection :=
  coordinateEquiv.symm.addEquiv.module ℂ

/-- The same actual coordinate map with its transported complex-linear structure. -/
def coordinates : QuadraticSection ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  coordinateEquiv.symm.addEquiv.linearEquiv ℂ

theorem coordinates_apply (Q : QuadraticSection) :
    coordinates Q=coordinateEquiv.symm Q := rfl

theorem coordinates_symm_apply (c : Fin 3 → ℂ) :
    coordinates.symm c=tripleSection c := rfl

theorem zero_representation : (0 : QuadraticSection)=tripleSection 0 := rfl

theorem add_representation (Q R : QuadraticSection) :
    Q+R=tripleSection (coordinateEquiv.symm Q+coordinateEquiv.symm R) := rfl

theorem smul_representation (a : ℂ) (Q : QuadraticSection) :
    a • Q=tripleSection (a • coordinateEquiv.symm Q) := rfl

/-- All evaluations, including totalized off-target zeros, retain the actual coordinate law. -/
theorem coordinate_evaluation (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ) :
    (coordinateEquiv.symm Q) 0*eval (standard 0) i k w+
      (coordinateEquiv.symm Q) 1*eval (standard 1) i k w+
      (coordinateEquiv.symm Q) 2*eval (standard 2) i k w=eval Q i k w := by
  simpa only [triple_eval] using
    congrArg (fun R => eval R i k w) (coordinateEquiv_roundtrip Q)

theorem eval_zero (i : Bool) (k : Kind) (w : ℂ) :
    eval (0 : QuadraticSection) i k w=0 := by
  rw [zero_representation,triple_eval]
  simp

theorem eval_add (Q R : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ) :
    eval (Q+R) i k w=eval Q i k w+eval R i k w := by
  rw [add_representation,triple_eval]
  simp only [Pi.add_apply]
  linear_combination coordinate_evaluation Q i k w+coordinate_evaluation R i k w

theorem eval_smul (a : ℂ) (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ) :
    eval (a • Q) i k w=a*eval Q i k w := by
  rw [smul_representation,triple_eval]
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination a*coordinate_evaluation Q i k w

/-- The new operations agree with the original holomorphic coefficient constructor. -/
theorem combine_eq_add_smul (a : ℂ) (Q : QuadraticSection) (b : ℂ) (R : QuadraticSection) :
    combine a Q b R=a • Q+b • R := by
  apply first_copy_ext
  intro k w hw
  rw [combine_eval,eval_add,eval_smul,eval_smul]

def basis : Module.Basis (Fin 3) ℂ QuadraticSection :=
  Module.Basis.ofEquivFun coordinates

/-- These basis vectors are the actual q0,q1,q2 sections, not arbitrary coordinates. -/
theorem basis_standard (n : Fin 3) : basis n=standard n := by
  change (Module.Basis.ofEquivFun coordinates) n=standard n
  rw [Module.Basis.coe_ofEquivFun]
  change tripleSection (Pi.single n (1 : ℂ))=standard n
  have hs : (Pi.single n (1 : ℂ) : Fin 3 → ℂ)=(fun j => if j=n then 1 else 0) := by
    funext j
    by_cases h : j=n
    · subst j
      simp
    · simp [Pi.single_apply,h,Ne.symm h]
  rw [hs]
  exact coordinate_vector n

/-- This is the complex rank of the primitive coefficient contract, not the spectral E1 rank. -/
theorem finrank_three : Module.finrank ℂ QuadraticSection=3 := by
  simpa using Module.finrank_eq_card_basis basis

theorem nonzero_model :
    eval (basis 0) false .zero 0≠0 ∧ eval (basis 2) true .zero 0≠0 ∧
      Module.finrank ℂ QuadraticSection=3 := by
  rw [basis_standard,basis_standard]
  refine ⟨?_,?_,finrank_three⟩
  · rw [genuine_branch_model.1]
    norm_num
  · rw [genuine_branch_model.2.1]
    norm_num
end Bolza.H0PrimitiveLinear

run_cmd do
  for n in [
      ``Bolza.H0PrimitiveLinear.primitiveAddCommGroup,
      ``Bolza.H0PrimitiveLinear.primitiveModule,
      ``Bolza.H0PrimitiveLinear.coordinates,
      ``Bolza.H0PrimitiveLinear.coordinates_apply,
      ``Bolza.H0PrimitiveLinear.coordinates_symm_apply,
      ``Bolza.H0PrimitiveLinear.zero_representation,
      ``Bolza.H0PrimitiveLinear.add_representation,
      ``Bolza.H0PrimitiveLinear.smul_representation,
      ``Bolza.H0PrimitiveLinear.coordinate_evaluation,
      ``Bolza.H0PrimitiveLinear.eval_zero,
      ``Bolza.H0PrimitiveLinear.eval_add,
      ``Bolza.H0PrimitiveLinear.eval_smul,
      ``Bolza.H0PrimitiveLinear.combine_eq_add_smul,
      ``Bolza.H0PrimitiveLinear.basis,
      ``Bolza.H0PrimitiveLinear.basis_standard,
      ``Bolza.H0PrimitiveLinear.finrank_three,
      ``Bolza.H0PrimitiveLinear.nonzero_model,
      ``AddEquiv.module,
      ``AddEquiv.linearEquiv,
      ``Module.Basis.ofEquivFun,
      ``Module.Basis.coe_ofEquivFun,
      ``Module.finrank_eq_card_basis] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveLinear.primitiveAddCommGroup
#print axioms Bolza.H0PrimitiveLinear.primitiveAddCommGroup
#print Bolza.H0PrimitiveLinear.primitiveModule
#print axioms Bolza.H0PrimitiveLinear.primitiveModule
#print Bolza.H0PrimitiveLinear.coordinates
#print axioms Bolza.H0PrimitiveLinear.coordinates
#print Bolza.H0PrimitiveLinear.coordinates_apply
#print axioms Bolza.H0PrimitiveLinear.coordinates_apply
#print Bolza.H0PrimitiveLinear.coordinates_symm_apply
#print axioms Bolza.H0PrimitiveLinear.coordinates_symm_apply
#print Bolza.H0PrimitiveLinear.zero_representation
#print axioms Bolza.H0PrimitiveLinear.zero_representation
#print Bolza.H0PrimitiveLinear.add_representation
#print axioms Bolza.H0PrimitiveLinear.add_representation
#print Bolza.H0PrimitiveLinear.smul_representation
#print axioms Bolza.H0PrimitiveLinear.smul_representation
#print Bolza.H0PrimitiveLinear.coordinate_evaluation
#print axioms Bolza.H0PrimitiveLinear.coordinate_evaluation
#print Bolza.H0PrimitiveLinear.eval_zero
#print axioms Bolza.H0PrimitiveLinear.eval_zero
#print Bolza.H0PrimitiveLinear.eval_add
#print axioms Bolza.H0PrimitiveLinear.eval_add
#print Bolza.H0PrimitiveLinear.eval_smul
#print axioms Bolza.H0PrimitiveLinear.eval_smul
#print Bolza.H0PrimitiveLinear.combine_eq_add_smul
#print axioms Bolza.H0PrimitiveLinear.combine_eq_add_smul
#print Bolza.H0PrimitiveLinear.basis
#print axioms Bolza.H0PrimitiveLinear.basis
#print Bolza.H0PrimitiveLinear.basis_standard
#print axioms Bolza.H0PrimitiveLinear.basis_standard
#print Bolza.H0PrimitiveLinear.finrank_three
#print axioms Bolza.H0PrimitiveLinear.finrank_three
#print Bolza.H0PrimitiveLinear.nonzero_model
#print axioms Bolza.H0PrimitiveLinear.nonzero_model
#print AddEquiv.module
#print axioms AddEquiv.module
#print AddEquiv.linearEquiv
#print axioms AddEquiv.linearEquiv
#print Module.Basis.ofEquivFun
#print axioms Module.Basis.ofEquivFun
#print Module.Basis.coe_ofEquivFun
#print axioms Module.Basis.coe_ofEquivFun
#print Module.finrank_eq_card_basis
#print axioms Module.finrank_eq_card_basis

run_cmd do
  for n in [
      ``Bolza.H0PrimitiveCompleteness.coordinateEquiv,
      ``Bolza.H0PrimitiveCompleteness.coordinateEquiv_roundtrip,
      ``Bolza.H0PrimitiveCompleteness.coordinate_vector,
      ``Bolza.H0QuadraticSectionsPrepared.eval,
      ``Bolza.H0QuadraticSectionsPrepared.combine,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveCompleteness.coordinateEquiv
#print axioms Bolza.H0PrimitiveCompleteness.coordinateEquiv
#print Bolza.H0PrimitiveCompleteness.coordinateEquiv_roundtrip
#print axioms Bolza.H0PrimitiveCompleteness.coordinateEquiv_roundtrip
#print Bolza.H0PrimitiveCompleteness.coordinate_vector
#print axioms Bolza.H0PrimitiveCompleteness.coordinate_vector
#print Bolza.H0QuadraticSectionsPrepared.eval
#print axioms Bolza.H0QuadraticSectionsPrepared.eval
#print Bolza.H0QuadraticSectionsPrepared.combine
#print axioms Bolza.H0QuadraticSectionsPrepared.combine
#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard
#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model

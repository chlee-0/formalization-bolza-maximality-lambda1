/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0PrimitiveLinearEquivalence
public import Bolza.H0PrimitiveLinear
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0RegularSectionBasis
open GluedCurve CurveAtlas H0ComplexRegularBundle H0QuadraticSectionsPrepared
open H0PrimitiveGlobalRegularity H0PrimitiveInverse H0PrimitiveLinearEquivalence
open H0PrimitiveCompleteness

local instance canonicalCotAdd : ∀ x : Space,
    ContinuousAdd (TangentSpace (modelWithCornersSelf ℂ ℂ) x →L[ℂ] ℂ) :=
  fun x => (ContinuousLinearMap.isTopologicalAddGroup
    (E := TangentSpace (modelWithCornersSelf ℂ ℂ) x) (F := ℂ) (σ := RingHom.id ℂ)).toContinuousAdd

/-- The transported basis of ALL actual analytic tensor sections. -/
def basis : Module.Basis (Fin 3) ℂ RegularTensorSection :=
  H0PrimitiveLinear.basis.map regularLinearEquiv

theorem basis_standard (n : Fin 3) :
    basis n = toRegularSection (standard n) := by
  change H0PrimitiveLinear.basis.map regularLinearEquiv n = toRegularSection (standard n)
  rw [Module.Basis.map_apply, H0PrimitiveLinear.basis_standard]
  rfl

/-- Complex coefficient coordinates of every native analytic section. -/
def coordinates : RegularTensorSection ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  regularLinearEquiv.symm.trans H0PrimitiveLinear.coordinates

theorem coordinates_apply (s : RegularTensorSection) :
    coordinates s = H0PrimitiveLinear.coordinates (fromRegularSection s) := rfl

theorem coordinates_symm_apply (c : Fin 3 → ℂ) :
    coordinates.symm c = toRegularSection (tripleSection c) := rfl

/-- Complex tensor-section rank, with no spectral or metric identification. -/
theorem finrank_three : Module.finrank ℂ RegularTensorSection = 3 := by
  simpa using Module.finrank_eq_card_basis basis

end Bolza.H0RegularSectionBasis

run_cmd do
  for n in [
      ``Bolza.H0RegularSectionBasis.basis,
      ``Bolza.H0RegularSectionBasis.basis_standard,
      ``Bolza.H0RegularSectionBasis.coordinates,
      ``Bolza.H0RegularSectionBasis.coordinates_apply,
      ``Bolza.H0RegularSectionBasis.coordinates_symm_apply,
      ``Bolza.H0RegularSectionBasis.finrank_three] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0RegularSectionBasis.basis
#print axioms Bolza.H0RegularSectionBasis.basis

#print Bolza.H0RegularSectionBasis.basis_standard
#print axioms Bolza.H0RegularSectionBasis.basis_standard

#print Bolza.H0RegularSectionBasis.coordinates
#print axioms Bolza.H0RegularSectionBasis.coordinates

#print Bolza.H0RegularSectionBasis.coordinates_apply
#print axioms Bolza.H0RegularSectionBasis.coordinates_apply

#print Bolza.H0RegularSectionBasis.coordinates_symm_apply
#print axioms Bolza.H0RegularSectionBasis.coordinates_symm_apply

#print Bolza.H0RegularSectionBasis.finrank_three
#print axioms Bolza.H0RegularSectionBasis.finrank_three


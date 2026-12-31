/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Reflection
import Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
import Bolza.R2EOctagonBelyiSide.SectorReflection
import Bolza.R2EOctagonBelyiSide.SectorVertices

/-! Descend the imaginary-axis reflection through the literal arithmetic
octagon group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonAxisDescent

open Set Topology
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open R2EOctagonBelyiSide.Action (XOct pOct octagonGroup TriangleQuotient pTriangle
  triangleGroup triangleMap triangleMap_pOct h)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.Vertex (vertex)
open R2EOctagonBelyiSide.SectorVertices (vertex_modulusSq)
open R2EOctagonBelyiSide.CompactBisectors (vertical_re)
open SpectralTrace.BolzaTriangleGeometryNormalizer (rotation_normalizes)
open ThinPartEmbeddedCollar (ambientOrbit ambientProjection_eq_iff ambientProjection_continuous)
open ThinPartUniformizingAction (nativeGroup nativeSL2 nativeSL2_apply nativeSL2_neg)
open R2AOctagonGenerators.MatrixBase (R D H theta u uInv coe_D coe_H coe_rotation rotation_inv)
open ThetaFamily.Reflection (conjugation conjugation_coe conjugation_involutive)

private def reflectedMatrix (A : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨!![A 0 0, -(A 0 1); -(A 1 0), A 1 1], by
    rw [Matrix.det_fin_two_of, neg_mul_neg, ← Matrix.det_fin_two]
    exact A.property⟩

private theorem conjugation_native (A : SL(2, ℝ)) (z : ℍ) :
    conjugation (nativeSL2 A z) = nativeSL2 (reflectedMatrix A) (conjugation z) := by
  apply UpperHalfPlane.coe_injective
  rw [conjugation_coe, nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply,
    nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply, conjugation_coe]
  simp only [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal,
    reflectedMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self_apply, Complex.ofReal_neg]
  rw [← neg_div]
  congr 1 <;> ring

private theorem reflected_R : reflectedMatrix R = R⁻¹ := by
  apply Subtype.ext
  rw [show R⁻¹ = R2AOctagonGenerators.MatrixBase.rotation (-theta) from rotation_inv theta]
  simp only [R, coe_rotation, reflectedMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Real.cos_neg, Real.sin_neg, neg_neg]

private theorem reflected_D : reflectedMatrix D = D := by
  apply Subtype.ext
  simp only [reflectedMatrix, coe_D, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, neg_zero]

private theorem conjugation_inv : conjugation⁻¹ = conjugation := by
  apply IsometryEquiv.ext
  intro z
  apply conjugation.injective
  change conjugation (conjugation.symm z) = conjugation (conjugation z)
  rw [conjugation.apply_symm_apply, conjugation_involutive]

private theorem conj_native (A : SL(2, ℝ)) :
    MulAut.conj conjugation (nativeSL2 A) = nativeSL2 (reflectedMatrix A) := by
  apply IsometryEquiv.ext
  intro z
  change conjugation (nativeSL2 A (conjugation⁻¹ z)) = _
  rw [conjugation_inv, conjugation_native, conjugation_involutive]

private theorem conj_rotation :
    MulAut.conj conjugation R2EOctagonBelyiSide.Action.rotation =
      R2EOctagonBelyiSide.Action.rotation⁻¹ := by
  unfold R2EOctagonBelyiSide.Action.rotation
  rw [conj_native, reflected_R, map_inv]

private theorem arithmetic_generators : octagonGroup =
    Subgroup.closure (range fun j : Fin 4 =>
      (R2EOctagonBelyiSide.Action.rotation ^ j.val)⁻¹ *
        nativeSL2 D * R2EOctagonBelyiSide.Action.rotation ^ j.val) := by
  change nativeGroup BolzaQuaternionOrder.lambdaB = _
  rw [nativeGroup, R2AOctagonGenerators.lambdaB_eq_closure, MonoidHom.map_closure]
  congr 1
  rw [← Set.range_comp']
  congr 1
  funext j
  simp only [Function.comp_apply, map_mul, map_inv, map_pow, R2EOctagonBelyiSide.Action.rotation]

theorem conjugation_preserves_octagon {g : ℍ ≃ᵢ ℍ} (hg : g ∈ octagonGroup) :
    MulAut.conj conjugation g ∈ octagonGroup := by
  let K := octagonGroup.comap (MulAut.conj conjugation).toMonoidHom
  have hD : nativeSL2 D ∈ octagonGroup := by
    rw [arithmetic_generators]
    apply Subgroup.subset_closure
    exact ⟨0, by simp⟩
  have hK : octagonGroup ≤ K := by
    rw [arithmetic_generators, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    change MulAut.conj conjugation
      ((R2EOctagonBelyiSide.Action.rotation ^ j.val)⁻¹ * nativeSL2 D *
        R2EOctagonBelyiSide.Action.rotation ^ j.val) ∈ octagonGroup
    simp only [map_mul, map_inv, map_pow, conj_rotation, inv_pow, inv_inv,
      conj_native, reflected_D]
    exact (Subgroup.mem_normalizer_iff.mp
      ((Subgroup.normalizer (octagonGroup : Set (ℍ ≃ᵢ ℍ))).pow_mem rotation_normalizes j.val)
        (nativeSL2 D)).mp hD
  exact hK hg

/-- The actual imaginary-axis reflection on the arithmetic quotient. -/
def axisQuotient : XOct → XOct :=
  Quotient.lift (pOct ∘ mirror) (by
    rintro z w ⟨g, hg⟩
    apply (ambientProjection_eq_iff octagonGroup _ _).mpr
    refine ⟨⟨MulAut.conj conjugation g.val, conjugation_preserves_octagon g.property⟩, ?_⟩
    change conjugation (g.val (conjugation⁻¹ (conjugation z))) = conjugation w
    rw [IsometryEquiv.inv_apply_self, hg])

theorem axisQuotient_proj (z : ℍ) : axisQuotient (pOct z) = pOct (mirror z) := rfl

theorem axisQuotient_continuous : Continuous axisQuotient := by
  apply (isQuotientMap_quotient_mk' (s := ambientOrbit octagonGroup)).continuous_iff.mpr
  exact (ambientProjection_continuous octagonGroup).comp conjugation.continuous

theorem axisQuotient_midpoint : axisQuotient (pOct midpoint) = pOct midpoint := by
  rw [axisQuotient_proj]
  apply congrArg pOct
  apply UpperHalfPlane.ext_re_im
  · simp [R2EOctagonBelyiSide.Points.midpoint, vertical_re]
  · simp

private theorem reflected_H : reflectedMatrix H = -H := by
  apply Subtype.ext
  simp only [reflectedMatrix, Matrix.SpecialLinearGroup.coe_neg, coe_H, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, neg_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem conj_halfTurn :
    MulAut.conj conjugation R2EOctagonBelyiSide.Action.halfTurn =
      R2EOctagonBelyiSide.Action.halfTurn := by
  unfold R2EOctagonBelyiSide.Action.halfTurn
  rw [conj_native, reflected_H, nativeSL2_neg]

theorem conjugation_preserves_triangle {g : ℍ ≃ᵢ ℍ} (hg : g ∈ triangleGroup) :
    MulAut.conj conjugation g ∈ triangleGroup := by
  let K := triangleGroup.comap (MulAut.conj conjugation).toMonoidHom
  have hK : triangleGroup ≤ K := by
    rw [R2EOctagonBelyiSide.Action.triangleGroup, Subgroup.closure_le]
    intro g' hg'
    change MulAut.conj conjugation g' ∈ triangleGroup
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg'
    rcases hg' with rfl | rfl
    · rw [conj_rotation]
      exact triangleGroup.inv_mem (Subgroup.subset_closure (by simp))
    · rw [conj_halfTurn]
      exact Subgroup.subset_closure (by simp)
  exact hK hg

private def axisOnTriangle : TriangleQuotient → TriangleQuotient :=
  Quotient.lift (pTriangle ∘ mirror) (by
    rintro z w ⟨g, hg⟩
    apply (ambientProjection_eq_iff triangleGroup _ _).mpr
    refine ⟨⟨MulAut.conj conjugation g.val, conjugation_preserves_triangle g.property⟩, ?_⟩
    change conjugation (g.val (conjugation⁻¹ (conjugation z))) = conjugation w
    rw [IsometryEquiv.inv_apply_self, hg])

private theorem axisOnTriangle_continuous : Continuous axisOnTriangle := by
  apply (isQuotientMap_quotient_mk' (s := ambientOrbit triangleGroup)).continuous_iff.mpr
  exact (ambientProjection_continuous triangleGroup).comp conjugation.continuous

private theorem axisOnTriangle_involutive : Function.Involutive axisOnTriangle := by
  intro q
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  change pTriangle (mirror (mirror z)) = pTriangle z
  rw [R2EOctagonBelyiSide.SectorReflection.mirror_mirror]

def axisTriangle : TriangleQuotient ≃ₜ TriangleQuotient where
  toFun := axisOnTriangle
  invFun := axisOnTriangle
  left_inv := axisOnTriangle_involutive
  right_inv := axisOnTriangle_involutive
  continuous_toFun := axisOnTriangle_continuous
  continuous_invFun := axisOnTriangle_continuous

theorem axisTriangle_proj (z : ℍ) : axisTriangle (pTriangle z) = pTriangle (mirror z) := rfl

theorem axisTriangle_center : axisTriangle (pTriangle center) = pTriangle center := by
  rw [axisTriangle_proj, R2EOctagonBelyiSide.SectorReflection.mirror_center]

theorem axisTriangle_midpoint : axisTriangle (pTriangle midpoint) = pTriangle midpoint := by
  have he := congrArg triangleMap axisQuotient_midpoint
  simpa only [axisQuotient_proj, triangleMap_pOct, axisTriangle_proj] using he

theorem axisTriangle_vertex : axisTriangle (pTriangle vertex) = pTriangle vertex := by
  rw [axisTriangle_proj]
  symm
  exact (ambientProjection_eq_iff triangleGroup _ _).mpr
    ⟨h, R2EOctagonBelyiSide.SectorReflection.halfTurn_eq_mirror vertex_modulusSq⟩

theorem axisTriangle_commutes (x : XOct) :
    triangleMap (axisQuotient x) = axisTriangle (triangleMap x) := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rfl

end Bolza.KYBall.OctagonAxisDescent

#print axioms Bolza.KYBall.OctagonAxisDescent.conjugation_preserves_octagon
#print axioms Bolza.KYBall.OctagonAxisDescent.axisQuotient_proj
#print axioms Bolza.KYBall.OctagonAxisDescent.axisQuotient_continuous
#print axioms Bolza.KYBall.OctagonAxisDescent.axisQuotient_midpoint
#print axioms Bolza.KYBall.OctagonAxisDescent.conjugation_preserves_triangle
#print axioms Bolza.KYBall.OctagonAxisDescent.axisTriangle_proj
#print axioms Bolza.KYBall.OctagonAxisDescent.axisTriangle_vertex
#print axioms Bolza.KYBall.OctagonAxisDescent.axisTriangle_commutes

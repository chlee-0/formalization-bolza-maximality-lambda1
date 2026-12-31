/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.H0RegularSectionBasis
import Bolza.WPNativeBolzaEvaluation
import Bolza.WPNativeHarmonicDescent
import Bolza.WPNativeQuadraticPairing

/-! The complex dimension of the native harmonic fields in the S42 chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.NativeFieldDimension

open Complex H0ComplexRegularBundle
attribute [local instance] WPNativeQuadraticPairing.sectionAddGroup
attribute [local instance] WPNativeQuadraticPairing.sectionModule
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule

/-- A conjugate-linear bijection preserves complex dimension. -/
private theorem finrank_eq_of_conjugate {A V : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V] {T : A → V} (hT : Function.Bijective T)
    (hAdd : ∀ x y, T (x + y) = T x + T y)
    (hSmul : ∀ (a : ℂ) x, T (a • x) = (starRingEnd ℂ) a • T x) :
    Module.finrank ℂ V = Module.finrank ℂ A := by
  let e : A ≃+ V := { Equiv.ofBijective T hT with map_add' := hAdd }
  exact (congrArg Cardinal.toNat
    (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
      (Function.Involutive.bijective Complex.conj_conj) hSmul)).symm

/-- The regular quadratic tensors correspond conjugate-linearly to the
native harmonic fields. Their complex dimension is three. -/
theorem finrank_three (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p) :
    Module.finrank ℂ (WPNativeBeltramiComplex.fields rho) = 3 := by
  let field := WPNativeLInfinityAnnihilator.regularField rho hr hpos
  have hInverse : Function.LeftInverse (WPNativeHarmonicPullback.fieldTensor rho hr) field :=
    WPNativeHarmonicDescent.tensor_regularField rho hr hpos
  have hField : Function.Bijective field :=
    ⟨hInverse.injective, WPNativeLInfinityAnnihilator.regularField_surjective rho hr hpos⟩
  exact (finrank_eq_of_conjugate (T := field) hField
    (WPNativeQuadraticPairing.regularField_add rho hr hpos)
    (WPNativeQuadraticPairing.regularField_conjugate_smul rho hr hpos)).trans
      H0RegularSectionBasis.finrank_three

/-- The WP normed structure uses the same complex module as the native fields. -/
theorem wp_finrank_three (G : WPNativeBolzaEvaluation.Geometry) (hS : WPNativeBolzaEvaluation.S_B) :
    letI := WPNativeBolzaEvaluation.normedGroup hS G
    letI := WPNativeBolzaEvaluation.normedSpace hS G
    Module.finrank ℂ (WPNativeBeltramiComplex.fields G.rho) = 3 := by
  letI := WPNativeBolzaEvaluation.normedGroup hS G
  letI := WPNativeBolzaEvaluation.normedSpace hS G
  exact finrank_three G.rho G.compatible G.positive

end Bolza.PaperSkeleton.IntegratedChart.NativeFieldDimension

#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeFieldDimension.finrank_three
#print axioms Bolza.PaperSkeleton.IntegratedChart.NativeFieldDimension.wp_finrank_three

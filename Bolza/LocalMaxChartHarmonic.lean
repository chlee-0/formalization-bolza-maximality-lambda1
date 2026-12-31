/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPNativeHarmonicDescent
public import Bolza.WPNativeQuadraticPairing
public import Bolza.T3NativeWPUnits
public import Bolza.H0PrimitiveInverse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.LocalMaxChartHarmonic

open Complex GluedCurve CurveAtlas H0ComplexRegularBundle H0QuadraticSectionsPrepared
open WPNativeBolzaEvaluation
open scoped BigOperators ComplexConjugate

attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
  WPNativeBeltramiComplex.complexModule WPNativeQuadraticPairing.sectionAddGroup
  WPNativeQuadraticPairing.sectionModule
attribute [local instance 2000] WPNativeQuadraticPairing.sectionAdd
  WPNativeQuadraticPairing.sectionSmul

/-- The manuscript's same-side map q ↦ conj(q)/rho
on all holomorphic quadratic sections and all independent native harmonic fields. -/
def quadraticToHarmonic (G : Geometry) :
    RegularTensorSection ≃ WPNativeBeltramiComplex.fields G.rho where
  toFun := WPNativeLInfinityAnnihilator.regularField G.rho G.compatible G.positive
  invFun := WPNativeHarmonicPullback.fieldTensor G.rho G.compatible
  left_inv := WPNativeHarmonicDescent.tensor_regularField G.rho G.compatible G.positive
  right_inv := WPNativeHarmonicPullback.fieldTensor_recovery G.rho G.compatible G.positive

theorem quadraticToHarmonic_formula (G : Geometry) (q : RegularTensorSection)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    WPNativeBeltramiField.coefficients (quadraticToHarmonic G q).val i k p =
      conj (coefficientAt q i k p.val) / (G.rho i k p : ℂ) := by
  change WPNativeBeltramiField.coefficients
    (WPNativeLInfinityAnnihilator.regularField G.rho G.compatible G.positive q).val i k p = _
  rw [WPNativeLInfinityAnnihilator.regularField_coefficients]
  rfl

theorem quadraticToHarmonic_add (G : Geometry) (q r : RegularTensorSection) :
    quadraticToHarmonic G (q + r) = quadraticToHarmonic G q + quadraticToHarmonic G r :=
  WPNativeQuadraticPairing.regularField_add G.rho G.compatible G.positive q r

theorem quadraticToHarmonic_conj_smul (G : Geometry) (a : ℂ) (q : RegularTensorSection) :
    quadraticToHarmonic G (a • q) = conj a • quadraticToHarmonic G q :=
  WPNativeQuadraticPairing.regularField_conjugate_smul G.rho G.compatible G.positive a q

theorem quadraticToHarmonic_real_smul (G : Geometry) (a : ℝ) (q : RegularTensorSection) :
    quadraticToHarmonic G ((a : ℂ) • q) = (a : ℂ) • quadraticToHarmonic G q := by
  rw [quadraticToHarmonic_conj_smul, Complex.conj_ofReal]

/-- Express the source v-basis in the actual H0 monomial coordinates. -/
def monomialCoordinates (d : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![d 0 + I * d 1, 2 * d 2, -d 0 + I * d 1]

theorem sourceCoordinates_surjective : Function.Surjective monomialCoordinates := by
  intro c
  refine ⟨![(c 0 - c 2) / 2, -I * (c 0 + c 2) / 2, c 1 / 2], ?_⟩
  funext n
  fin_cases n <;> simp [monomialCoordinates] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem field_in_monomial_coordinates (G : Geometry) (z : Fin 3 → ℂ) :
    T3QuadraticDictionary.field G z = quadraticToHarmonic G
      (H0PrimitiveGlobalRegularity.toRegularSection
        (H0PrimitiveCompleteness.tripleSection
          (monomialCoordinates (T3QuadraticDictionary.quadraticCoordinates z)))) := by
  let d := T3QuadraticDictionary.quadraticCoordinates z
  let Q := H0PrimitiveCompleteness.tripleSection (monomialCoordinates d)
  let q := H0PrimitiveGlobalRegularity.toRegularSection Q
  change T3QuadraticDictionary.field G z = quadraticToHarmonic G q
  apply (WPNativeBeltramiComplex.coefficientsAddEquiv G.rho).injective
  apply Subtype.ext
  change WPNativeBeltramiField.coefficients (T3QuadraticDictionary.field G z).val =
    WPNativeBeltramiField.coefficients (quadraticToHarmonic G q).val
  rw [T3QuadraticDictionary.field_coefficients]
  funext i k p
  rw [quadraticToHarmonic_formula]
  have hw : chart i k p.val ∈ (parameters k : Set ℂ) := by
    simpa only [chart_target] using (chart i k).map_source p.property
  have hq : coefficientAt q i k p.val = eval Q i k (chart i k p.val) := by
    rw [← H0PrimitiveInverse.eval_from_on_chart q i k p.val p.property]
    change eval (H0PrimitiveInverse.fromRegularSection
      (H0PrimitiveGlobalRegularity.toRegularSection Q)) i k (chart i k p.val) = _
    rw [H0PrimitiveInverse.fromRegularSection_toRegularSection]
  have hcomb : QuadraticNorm.combination d i k p = eval Q i k (chart i k p.val) := by
    change _ = eval (H0PrimitiveCompleteness.tripleSection (monomialCoordinates d))
      i k (chart i k p.val)
    rw [H0PrimitiveCompleteness.triple_eval, standard_eval 0 i k _ hw,
      standard_eval 1 i k _ hw, standard_eval 2 i k _ hw]
    simp [QuadraticNorm.combination, Fin.sum_univ_three, QuadraticDifferential.sourceField,
      QuadraticDifferential.sourceCoefficient, monomialCoordinates]
    <;> ring
  change conj (QuadraticNorm.combination d i k p) / (G.rho i k p : ℂ) = _
  rw [hq, hcomb]

theorem field_surjective (G : Geometry) : Function.Surjective (T3QuadraticDictionary.field G) := by
  intro F
  let q := (quadraticToHarmonic G).symm F
  obtain ⟨d, hd⟩ := sourceCoordinates_surjective (H0RegularSectionBasis.coordinates q)
  refine ⟨T3QuadraticDictionary.quadraticCoordinates d, ?_⟩
  rw [field_in_monomial_coordinates, T3QuadraticDictionary.quadraticCoordinates_involution, hd,
    ← H0RegularSectionBasis.coordinates_symm_apply, LinearEquiv.symm_apply_apply]
  exact (quadraticToHarmonic G).apply_symm_apply F

theorem normalizedDirection_surjective (G : Geometry) :
    Function.Surjective (fun c : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      T3NativeWPUnits.normalizedDirection G c.1 c.2) := by
  intro z
  let s := Real.sqrt (T3NativeWPUnits.weight G)
  let x : Fin 3 → ℝ := fun n => (z n).re
  let y : Fin 3 → ℝ := fun n => (z n).im
  refine ⟨(s • T3Corrector.DT x, s • T3Corrector.DT y), ?_⟩
  funext n
  change (s : ℂ)⁻¹ * T3QuadraticDictionary.direction
    (s • T3Corrector.DT x) (s • T3Corrector.DT y) n = z n
  simp only [T3QuadraticDictionary.direction_eq, map_smul, T3Corrector.DT_involution]
  change (s : ℂ)⁻¹ * (((s * x n : ℝ) : ℂ) + I * ((s * y n : ℝ) : ℂ)) = z n
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T3NativeWPUnits.scale_pos G).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_mul, show
    (s : ℂ) * (x n : ℂ) + I * ((s : ℂ) * (y n : ℂ)) =
      (s : ℂ) * ((x n : ℂ) + (y n : ℂ) * I) by ring,
    ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  exact Complex.re_add_im (z n)

end Bolza.LocalMaxChartHarmonic

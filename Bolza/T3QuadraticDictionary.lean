/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3Corrector
public import Bolza.QuadraticNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3QuadraticDictionary
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation

/-- The source v-basis numerators. These are not the three monomial q_j. -/
def polynomial (n : Fin 3) (z : ℂ) : ℂ := ![1-z^2,I*(1+z^2),2*z] n

/-- The source's conjugated polynomial, including the minus sign on i. -/
def conjugatePolynomial (n : Fin 3) (zs : ℂ) : ℂ := ![1-zs^2,-I*(1+zs^2),2*zs] n

theorem polynomial_conj (n : Fin 3) (z : ℂ) :
    conj (polynomial n z)=conjugatePolynomial n (conj z) := by
  fin_cases n <;> simp [polynomial,conjugatePolynomial,map_ofNat] <;> ring

/-- Actual q_j in a regular affine graph chart; ramified charts stay intrinsic. -/
theorem monomial_graph (n : Fin 3) (q : Affine) (hy : q.val.2≠0)
    (w : ℂ) (hw : w∈parameters (.graph q hy)) :
    QuadraticDifferential.coefficient n false (.graph q hy) w=w^n.val/(w^5-w) := by
  rw [QuadraticDifferential.coefficient_graph n q hy w hw]
  have h := parameter_on_curve (.graph q hy) w hw
  change QuadraticDifferential.Y (.graph q hy) w ^ 2=w^5-w at h
  rw [h]

theorem source_graph (n : Fin 3) (q : Affine) (hy : q.val.2≠0)
    (w : ℂ) (hw : w∈parameters (.graph q hy)) :
    QuadraticDifferential.sourceCoefficient n false (.graph q hy) w=
      polynomial n w/(w^5-w) := by
  have h0 := monomial_graph 0 q hy w hw
  have h1 := monomial_graph 1 q hy w hw
  have h2 := monomial_graph 2 q hy w hw
  fin_cases n <;> simp [QuadraticDifferential.sourceCoefficient,polynomial,h0,h1,h2] <;> ring

/-- All-chart holomorphy uses the existing genuine coefficients, including infinity. -/
theorem source_analytic (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    ContDiffAt ℂ ω (QuadraticDifferential.sourceCoefficient n i k) w :=
  QuadraticDifferential.source_analytic n i k w hw

/-- QuadraticNorm.mu is antilinear. The numerical Beltrami direction is linear. -/
def quadraticCoordinates (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun n => conj (z n)

theorem quadraticCoordinates_involution (z : Fin 3 → ℂ) :
    quadraticCoordinates (quadraticCoordinates z)=z := by
  funext n
  simp [quadraticCoordinates]

/-- The source complex direction has DT once, with its established signs. -/
def direction (x y : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun n => (T3Corrector.dt n : ℂ)*((x n : ℂ)+I*(y n : ℂ))

theorem direction_eq (x y : Fin 3 → ℝ) (n : Fin 3) :
    direction x y n=(T3Corrector.DT x n : ℂ)+I*(T3Corrector.DT y n : ℂ) := by
  simp [direction,T3Corrector.DT,Complex.ofReal_mul]
  ring

theorem quadraticCoordinates_direction (x y : Fin 3 → ℝ) (n : Fin 3) :
    quadraticCoordinates (direction x y) n=
      (T3Corrector.dt n : ℂ)*((x n : ℂ)-I*(y n : ℂ)) := by
  simp [quadraticCoordinates,direction,map_mul,map_add,sub_eq_add_neg]

/-- Native local family for the source's sum z_v mu_v, not sum conj(z_v) mu_v. -/
def mu (G : Geometry) (z : Fin 3 → ℂ) : WPHarmonicNorm.LocalFamily :=
  QuadraticNorm.mu (quadraticCoordinates z) G.rho

theorem mu_expansion (G : Geometry) (z : Fin 3 → ℂ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) :
    mu G z i k p=∑ n : Fin 3,z n*QuadraticDifferential.beltrami n G.rho i k p := by
  rw [mu,QuadraticNorm.mu_expansion]
  simp [quadraticCoordinates]

theorem mu_direction (G : Geometry) (x y : Fin 3 → ℝ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) :
    mu G (direction x y) i k p=
      ∑ n : Fin 3,((T3Corrector.DT x n : ℂ)+I*(T3Corrector.DT y n : ℂ))*
        QuadraticDifferential.beltrami n G.rho i k p := by
  rw [mu_expansion]
  simp only [direction_eq]

theorem mu_compatible (G : Geometry) (z : Fin 3 → ℂ) :
    BeltramiEnergy.Compatible (mu G z) :=
  QuadraticNorm.mu_compatible _ G.rho G.compatible G.positive

/-- Recover the actual holomorphic quadratic coefficient from the Beltrami family. -/
theorem localQuadratic (G : Geometry) (z : Fin 3 → ℂ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) :
    WPHarmonicTensorAdmission.localQuadratic (mu G z) G.rho i k p=
      QuadraticNorm.combination (quadraticCoordinates z) i k p := by
  unfold WPHarmonicTensorAdmission.localQuadratic mu QuadraticNorm.mu
  rw [map_div₀,conj_conj,Complex.conj_ofReal]
  have hr : (G.rho i k p : ℂ)≠0 := by exact_mod_cast ne_of_gt (G.positive i k p)
  field_simp [hr]
  <;> ring

/-- Genuine-domain coefficients, not totalized off-domain values, prove harmonicity. -/
theorem mu_harmonic (G : Geometry) (z : Fin 3 → ℂ) :
    WPHarmonicTensorAdmission.Harmonic (mu G z) G.rho := by
  intro i k w hw
  have he : H0QuadraticSectionsPrepared.extend
      (WPHarmonicTensorAdmission.parameterCoefficients (mu G z) G.rho) i k
      =ᶠ[𝓝 w] QuadraticNorm.parameterCombination (quadraticCoordinates z) i k := by
    filter_upwards [(parameters k).isOpen.mem_nhds hw] with v hv
    unfold H0QuadraticSectionsPrepared.extend
    split_ifs with h
    · change WPHarmonicTensorAdmission.localQuadratic (mu G z) G.rho i k
        (WPHarmonicTensorAdmission.parameterPoint i k ⟨v,h⟩)=_
      rw [localQuadratic,QuadraticNorm.combination_in_chart]
      congr 1
      exact (chart i k).right_inv (by rw [chart_target];exact h)
    · exact (h hv).elim
  have hdiff := (QuadraticNorm.parameterCombination_analytic
    (quadraticCoordinates z) i k w hw).differentiableAt (by simp)
  exact (hdiff.congr_of_eventuallyEq he).differentiableWithinAt

/-- Actual anti-complex-linear tangent endomorphism, admitted by proved harmonicity. -/
def field (G : Geometry) (z : Fin 3 → ℂ) : WPNativeBeltramiComplex.fields G.rho :=
  ⟨WPNativeBeltramiField.forward (mu G z) MeasurableFrame.canonicalCover,
    WPNativeBeltramiField.forward_antiI _ (mu_compatible G z) _,
    (WPNativeBeltramiField.harmonic_forward _ (mu_compatible G z)
      G.rho MeasurableFrame.canonicalCover).2 (mu_harmonic G z)⟩

theorem field_coefficients (G : Geometry) (z : Fin 3 → ℂ) :
    WPNativeBeltramiField.coefficients (field G z).val=mu G z :=
  WPNativeBeltramiField.coefficients_forward _ (mu_compatible G z) _

/-- Actual source metric and native measure; this is not a numeric source WP integral. -/
theorem wpNormSq (G : Geometry) (z : Fin 3 → ℂ) :
    WPNativeBeltramiField.wpNormSq (field G z).val G.metric
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)=
    LocalMaximalityWPNorm.wpNormSq
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (BeltramiEnergy.selected MeasurableFrame.canonicalCover (mu G z)) := by
  rw [WPNativeBeltramiField.wpNormSq_eq (field G z).val (field G z).property.1
    MeasurableFrame.canonicalCover G.rho G.compatible G.metric G.assembled,
    field_coefficients]

/-- The established native WP norm, with the same explicit systole input as F003. -/
theorem native_norm (hS : S_B) (G : Geometry) (z : Fin 3 → ℂ) :
    letI := normedGroup hS G
    ‖field G z‖=Real.sqrt (LocalMaximalityWPNorm.wpNormSq
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (BeltramiEnergy.selected MeasurableFrame.canonicalCover (mu G z))) := by
  letI := normedGroup hS G
  rw [WPNativeBolzaEvaluation.native_norm hS G,wpNormSq]

end Bolza.T3QuadraticDictionary

run_cmd do
  for n in [
    ``Bolza.T3QuadraticDictionary.polynomial,
    ``Bolza.T3QuadraticDictionary.conjugatePolynomial,
    ``Bolza.T3QuadraticDictionary.polynomial_conj,
    ``Bolza.T3QuadraticDictionary.monomial_graph,
    ``Bolza.T3QuadraticDictionary.source_graph,
    ``Bolza.T3QuadraticDictionary.source_analytic,
    ``Bolza.T3QuadraticDictionary.quadraticCoordinates,
    ``Bolza.T3QuadraticDictionary.quadraticCoordinates_involution,
    ``Bolza.T3QuadraticDictionary.direction,
    ``Bolza.T3QuadraticDictionary.direction_eq,
    ``Bolza.T3QuadraticDictionary.quadraticCoordinates_direction,
    ``Bolza.T3QuadraticDictionary.mu,
    ``Bolza.T3QuadraticDictionary.mu_expansion,
    ``Bolza.T3QuadraticDictionary.mu_direction,
    ``Bolza.T3QuadraticDictionary.mu_compatible,
    ``Bolza.T3QuadraticDictionary.localQuadratic,
    ``Bolza.T3QuadraticDictionary.mu_harmonic,
    ``Bolza.T3QuadraticDictionary.field,
    ``Bolza.T3QuadraticDictionary.field_coefficients,
    ``Bolza.T3QuadraticDictionary.wpNormSq,
    ``Bolza.T3QuadraticDictionary.native_norm] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.polynomial
#print axioms Bolza.T3QuadraticDictionary.polynomial
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.conjugatePolynomial
#print axioms Bolza.T3QuadraticDictionary.conjugatePolynomial
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.polynomial_conj
#print axioms Bolza.T3QuadraticDictionary.polynomial_conj
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.monomial_graph
#print axioms Bolza.T3QuadraticDictionary.monomial_graph
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.source_graph
#print axioms Bolza.T3QuadraticDictionary.source_graph
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.source_analytic
#print axioms Bolza.T3QuadraticDictionary.source_analytic
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.quadraticCoordinates
#print axioms Bolza.T3QuadraticDictionary.quadraticCoordinates
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.quadraticCoordinates_involution
#print axioms Bolza.T3QuadraticDictionary.quadraticCoordinates_involution
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.direction
#print axioms Bolza.T3QuadraticDictionary.direction
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.direction_eq
#print axioms Bolza.T3QuadraticDictionary.direction_eq
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.quadraticCoordinates_direction
#print axioms Bolza.T3QuadraticDictionary.quadraticCoordinates_direction
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.mu
#print axioms Bolza.T3QuadraticDictionary.mu
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.mu_expansion
#print axioms Bolza.T3QuadraticDictionary.mu_expansion
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.mu_direction
#print axioms Bolza.T3QuadraticDictionary.mu_direction
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.mu_compatible
#print axioms Bolza.T3QuadraticDictionary.mu_compatible
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.localQuadratic
#print axioms Bolza.T3QuadraticDictionary.localQuadratic
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.mu_harmonic
#print axioms Bolza.T3QuadraticDictionary.mu_harmonic
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.field
#print axioms Bolza.T3QuadraticDictionary.field
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.field_coefficients
#print axioms Bolza.T3QuadraticDictionary.field_coefficients
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.wpNormSq
#print axioms Bolza.T3QuadraticDictionary.wpNormSq
set_option pp.proofs true in
#print Bolza.T3QuadraticDictionary.native_norm
#print axioms Bolza.T3QuadraticDictionary.native_norm

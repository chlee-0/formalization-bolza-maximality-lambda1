/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeDirectionSphere
public import Bolza.T3NativeWPUnits

/-! WP scale of the unit coefficient directions.

`NativeDirectionSphere.native_sphere_inputs` parametrizes directions by
`nu = ∑ x m • NU m + ∑ ys m • (I • NU m)` with `∑ x² + ∑ ys² = 1`. This module identifies that
coefficient sphere with a WP sphere on the SAME native volume:

* `selected_expansion`: `QuadraticGram.selectedMap C rho z = ∑ n, conj (z n) • NU n`
  (`QuadraticNorm.mu_expansion` on each Borel cell).
* `sphere_selected`: the direction is `selectedMap` of `z n = x n - I * ys n`.
* `native_direction_scale`: `FormPullback.wp mu0 nu nu = weight G * (∑ x² + ∑ ys²)`, from
  `SourceHermitian.coefficientForm_diagonal` (scalar six-column Gram, actual density and
  generator measure laws) and `T3NativeWPMeasure.native_volume` (realAtlasVolume = mu0).
* `native_unit_scale`: with `0 < weight G`, `∑ x² + ∑ ys² = 1` iff `wp mu0 nu nu = weight G`.

So the unit coefficient directions are exactly the directions in the real span of `NU`,
`I • NU` with WP pairing `weight G`, one fixed exact positive native integral. `weight G` is not
assigned a decimal; the harmonic-chart WP normalization of the manuscript (unit WP norm, the
radius 0.2483) is a further identification of this scale. No family realization, chart/WP
coverage, radius or local maximality follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeDirectionScale
open Complex Set Topology MeasureTheory Bundle
open GluedCurve CurveAtlas
open scoped ENNReal Manifold ContDiff ComplexConjugate

/-- The selected source map is the conjugate expansion in the source basis. -/
theorem selected_expansion (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (z : Fin 3 → ℂ) :
    QuadraticGram.selectedMap C rho z =
      ∑ n, conj (z n) • GeneratorTransport.sourceSelected C rho n := by
  funext p
  obtain ⟨j, hj⟩ := C.mem_cell p
  change BeltramiEnergy.selected C (QuadraticNorm.mu z rho) p = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, GeneratorTransport.sourceSelected,
    BeltramiEnergy.selected_of_mem C _ hj]
  exact QuadraticNorm.mu_expansion z rho _ _ _

/-- The coefficient direction is `selectedMap` of `x - I * ys`. -/
theorem sphere_selected (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (x ys : Fin 3 → ℝ) :
    NativeDirectionSphere.sphereDir (GeneratorTransport.sourceSelected C rho)
        (fun m => I • GeneratorTransport.sourceSelected C rho m) x ys =
      QuadraticGram.selectedMap C rho (fun n => (x n : ℂ) - I * (ys n : ℂ)) := by
  rw [selected_expansion]
  funext p
  simp only [NativeDirectionSphere.sphereDir, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, smul_eq_mul,
    Complex.real_smul]
  ring

theorem norm_sq_coeff (a b : ℝ) : ‖(a : ℂ) - I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- The WP pairing of a coefficient direction on the SAME native volume. -/
theorem native_direction_scale (x ys : Fin 3 → ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    FormPullback.wp mu0 (NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x ys)
        (NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x ys) =
      T3NativeWPUnits.weight G * (∑ m, x m ^ 2 + ∑ m, ys m ^ 2) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI := T3NativeWPMeasure.finite_native_volume G
  rw [sphere_selected, ← T3NativeWPMeasure.native_volume G]
  have h := SourceHermitian.coefficientForm_diagonal MeasurableFrame.canonicalCover
    G.rho G.compatible (T3NativeWPGram.rho_continuous G) G.positive
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
    (T3NativeWPDensity.density_invariant G) (T3NativeWPGenerators.native_measurePreserving G)
    (fun n => (x n : ℂ) - I * (ys n : ℂ))
  rw [QuadraticGram.coefficientForm_apply] at h
  rw [h]
  unfold T3NativeWPUnits.weight
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => norm_sq_coeff (x n) (ys n)

/-- The coefficient unit sphere is the WP sphere of pairing `weight G`. -/
theorem native_unit_scale (x ys : Fin 3 → ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (∑ m, x m ^ 2 + ∑ m, ys m ^ 2 = 1 ↔
      FormPullback.wp mu0 (NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x ys)
        (NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x ys) =
        T3NativeWPUnits.weight G) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  have hw : 0 < T3NativeWPUnits.weight G := T3NativeWPGram.weight_positive G
  rw [native_direction_scale G x ys]
  constructor
  · intro h; rw [h, mul_one]
  · intro h
    have h2 : T3NativeWPUnits.weight G * (∑ m, x m ^ 2 + ∑ m, ys m ^ 2) =
        T3NativeWPUnits.weight G * 1 := by rw [h, mul_one]
    exact mul_left_cancel₀ hw.ne' h2

/-- Nonvacuous instance of `norm_sq_coeff`. -/
theorem example_norm : ‖((3 : ℝ) : ℂ) - I * ((4 : ℝ) : ℂ)‖ ^ 2 = 25 := by
  rw [norm_sq_coeff]; norm_num

end Bolza.NativeDirectionScale

run_cmd do
  for n in [``Bolza.NativeDirectionScale.selected_expansion,
      ``Bolza.NativeDirectionScale.sphere_selected,
      ``Bolza.NativeDirectionScale.norm_sq_coeff,
      ``Bolza.NativeDirectionScale.native_direction_scale,
      ``Bolza.NativeDirectionScale.native_unit_scale,
      ``Bolza.NativeDirectionScale.example_norm] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeDirectionScale.selected_expansion
#print axioms Bolza.NativeDirectionScale.sphere_selected
#print axioms Bolza.NativeDirectionScale.norm_sq_coeff
#print axioms Bolza.NativeDirectionScale.native_direction_scale
#print axioms Bolza.NativeDirectionScale.native_unit_scale
#print axioms Bolza.NativeDirectionScale.example_norm

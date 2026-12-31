/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BolzaSpectralInputDefs
public import Bolza.T3NativeWPGenerators
public import Bolza.VectorTrial

/-! The native Rayleigh inequality for the three marked sphere coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeSphereAreaUpper

open Bundle Filter GluedCurve MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold

local notation "coord" => SphereGeneratorAction.coordinates

/-- The three literal coordinates have total pointwise square equal to one. -/
theorem coordinate_square_sum (p : Space) : (∑ i : Fin 3, coord p i ^ 2) = 1 := by
  have hn : ‖(SphereMarking.surface p : SphereMarking.Ambient)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (SphereMarking.surface p).property
  have hs : ‖(SphereMarking.surface p : SphereMarking.Ambient)‖ ^ 2 = 1 := by
    rw [hn, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hs
  simp only [Fin.sum_univ_three] at hs
  simp [SphereGeneratorAction.coordinates, Fin.sum_univ_three] <;> linarith only [hs]

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "atlas" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric

private theorem integral_zero_of_flip (f : Space → ℝ) (k : GeneratorTransport.Generator)
    (hk : ∀ p, f (k.homeomorph p) = -f p) : ∫ p, f p ∂atlas = 0 := by
  have he := (T3NativeWPGenerators.native_measurePreserving G k).integral_comp
    k.homeomorph.measurableEmbedding f
  simp only [Function.comp_apply, hk, integral_neg] at he
  linarith only [he]

/-- Each literal sphere coordinate has zero native mean by a half-turn. -/
theorem coordinate_mean_zero (i : Fin 3) : ∫ p, coord p i ∂atlas = 0 := by
  let flip : Fin 3 → GeneratorTransport.Generator := ![.reciprocal, .negation, .negation]
  apply integral_zero_of_flip G _ (flip i)
  intro p
  change coord ((flip i).homeomorph p) i = -coord p i
  rw [SphereGeneratorAction.coordinate_matrix]
  fin_cases i <;>
    norm_num [flip, SphereGeneratorAction.matrix, Octahedral.turnX, Octahedral.turnZ,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "src" => LocalMaximalityCurveDensityTransport.sourceVolume
  G.metric G.group G.disjoint G.quotient
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

private theorem coordinate_smooth (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun p => coord p i) :=
  (VectorTrial.coordinates_analytic i).of_le (by simp)

/-- Original metric Dirichlet energy of one smooth sphere coordinate. -/
def coordinateEnergy (i : Fin 3) : ℝ := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  let grad := ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
    (fun p => coord p i)
  exact ∫ p, @inner ℝ (TangentSpace P p) _ (grad p) (grad p) ∂vol

variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Summing the three full-H1 Rayleigh bounds gives the native area times
the actual first positive value on the left. -/
theorem lambda_mul_area_le_coordinate_energy :
    BolzaSpectralInput.lambdaB G A * (atlas).real univ ≤
      ∑ i : Fin 3, coordinateEnergy G i := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  have hcoord (i : Fin 3) :
      BolzaSpectralInput.lambdaB G A * (∫ p, coord p i ^ 2 ∂vol) ≤ coordinateEnergy G i := by
    let f : Space → ℝ := fun p => coord p i
    let u := T3AxialBaseline.liftSmooth G A f (coordinate_smooth i)
    let v := ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u
    have hv : ∀ᵐ p ∂vol, v p = f p :=
      T3AxialBaseline.liftSmooth_ae G A f (coordinate_smooth i)
    have hmean : ∫ p, v p ∂vol = 0 := by
      rw [integral_congr_ae hv]
      change ∫ p, f p ∂src = 0
      rw [WPNativeBolzaEvaluation.native_area G]
      exact coordinate_mean_zero G i
    have hmass : ‖v‖ ^ 2 = ∫ p, f p ^ 2 ∂vol := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with p hp
      change inner ℝ (v p) (v p) = f p ^ 2
      rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have henergy : ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection
        G.quotient G.projection_eq G.localDiffeo HG A u u = coordinateEnergy G i :=
      T3AxialBaseline.liftSmooth_dirichlet G A f f (coordinate_smooth i) (coordinate_smooth i)
    have hb := ThinPartSourceThin.firstValue_bound G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A u hmean
    change BolzaSpectralInput.lambdaB G A * ‖v‖ ^ 2 ≤
      ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection
        G.quotient G.projection_eq G.localDiffeo HG A u u at hb
    rwa [hmass, henergy] at hb
  have hInt (i : Fin 3) : Integrable (fun p => coord p i ^ 2) vol := by
    simpa only [pow_two] using T3AxialBaseline.liftSmooth_mass_integrable G A
      (fun p => coord p i) (fun p => coord p i) (coordinate_smooth i) (coordinate_smooth i)
  have harea : (∑ i : Fin 3, ∫ p, coord p i ^ 2 ∂vol) = (atlas).real univ := calc
    _ = ∫ p, ∑ i : Fin 3, coord p i ^ 2 ∂vol :=
      (integral_finsetSum _ (fun i _ => hInt i)).symm
    _ = ∫ _ : Space, (1 : ℝ) ∂vol := by simp only [coordinate_square_sum]
    _ = (vol).real univ := by rw [integral_const, smul_eq_mul, mul_one]
    _ = (atlas).real univ := by
      change (src).real univ = _
      rw [WPNativeBolzaEvaluation.native_area G]
  have hsum := Finset.sum_le_sum (fun (i : Fin 3) (_ : i ∈ Finset.univ) => hcoord i)
  rwa [← Finset.mul_sum, harea] at hsum

end Bolza.NativeSphereAreaUpper

#print axioms Bolza.NativeSphereAreaUpper.coordinate_square_sum
#print axioms Bolza.NativeSphereAreaUpper.coordinate_mean_zero
#print axioms Bolza.NativeSphereAreaUpper.coordinateEnergy
#print axioms Bolza.NativeSphereAreaUpper.lambda_mul_area_le_coordinate_energy

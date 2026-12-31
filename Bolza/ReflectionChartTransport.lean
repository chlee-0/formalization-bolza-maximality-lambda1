/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorDensityInvariant
public import Bolza.T3NativeWPReflection

/-! Chart-pair covector law of the actual antiholomorphic reflection (anti = true).

For the generators the chart transition is holomorphic and `GeneratorChartTransport` and
`GeneratorDensityInvariant` give `localCoefficient = target coefficient · pullPhase d`.
The reflection transition `ReflectionDifferential.coordinateMap` is
`coordinate ∘ move ∘ ambient ∘ parameter` with `ambient` componentwise conjugation, so its
real derivative is conjugate linear. Here:

* `conj_linear_apply`, `comp_conj_linear`, `coefficient_anti` (generic algebra).
* `fderiv_conj`, `fderiv_formula`: `fderiv ℝ coordinateMap w z = D · conj z`,
  `D = derivative i j k l w = fderiv ℝ coordinateMap w 1`.
* `differential_formula`: the chart coordinates of `dR_p v` are `D · conj (coordinates of v)`.
* `reflection_complex_isometry`: from the derived `T3NativeWPReflection.metric`.
* `density_law`: `G.rho i k p = G.rho j l (R p) · ‖D‖²`; `derivative_ne_zero` follows from
  positivity of the densities.
* `coefficient_law`: `localCoefficient G.rho i k p v =
  conj (localCoefficient G.rho j l (R p) (dR_p v)) · pullPhase (conj D)`, the
  `FormPullback.Change` covector law with `anti = true` in ONE chart pair;
  `phase_unit`: the phase has norm one.

No isometry, density or regularity premise for the reflection is supplied. Not proved here:
the change to `MeasurableFrame.Cover` cell charts, the raw law, the `Change` assembly and
the Beltrami action. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ReflectionChartTransport
open Complex Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas ReflectionDifferential

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)

/-! ### Generic algebra -/

/-- A real-linear map with `T (I z) = -I T z` is `z ↦ T 1 * conj z`. -/
theorem conj_linear_apply (T : ℂ →L[ℝ] ℂ) (h : ∀ z, T (I * z) = -I * T z) (z : ℂ) :
    T z = T 1 * conj z := by
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hI : T I = -I * T 1 := by simpa using h 1
  have hc : conj z = (z.re : ℂ) - z.im * I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul, hc]
  ring

/-- ℂ-linear ∘ conjugate-linear ∘ ℂ-linear is conjugate linear. -/
theorem comp_conj_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : F →L[ℂ] ℂ) (A : E →L[ℝ] F) (Q : ℂ →L[ℂ] E)
    (hA : ∀ x, A (I • x) = -I • A x) (z : ℂ) :
    ((L.restrictScalars ℝ).comp (A.comp (Q.restrictScalars ℝ))) (I * z) =
      -I * ((L.restrictScalars ℝ).comp (A.comp (Q.restrictScalars ℝ))) z := by
  change L (A (Q (I • z))) = -I * L (A (Q z))
  rw [map_smul, hA, map_smul, smul_eq_mul]

/-- The normalized conjugate coefficient under a conjugate-linear transport `c ↦ D conj c`. -/
theorem coefficient_anti (c D : ℂ) (r r' : ℝ) (hD : D ≠ 0) (hr' : 0 ≤ r')
    (hr : r = r' * ‖D‖ ^ 2) :
    ((Real.sqrt r / 2 : ℝ) : ℂ) * conj c =
      conj ((((Real.sqrt r' / 2 : ℝ) : ℂ)) * conj (D * conj c)) * (conj D / (‖D‖ : ℂ)) := by
  have hn : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hD
  have hsq : Real.sqrt r = Real.sqrt r' * ‖D‖ := by
    rw [hr, Real.sqrt_mul hr', Real.sqrt_sq (norm_nonneg D)]
  have hdd : (‖D‖ : ℂ) ^ 2 = conj D * D := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  have hnc : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hsq]
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  field_simp
  linear_combination (Real.sqrt r' * conj c) * hdd

/-! ### The reflection transition is conjugate linear -/

theorem ambient_conj (i : Bool) (x : ℂ × ℂ) :
    GlobalReflection.ambientLinear i (I • x) = -I • GlobalReflection.ambientLinear i x := by
  change GlobalReflection.ambient i (I • x) = -I • GlobalReflection.ambient i x
  cases i <;> ext <;> simp [GlobalReflection.ambient, map_mul]

/-- The real derivative of the literal reflection transition is conjugate linear. -/
theorem fderiv_conj (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l)
    (z : ℂ) :
    fderiv ℝ (coordinateMap i j k l) w (I * z) = -I * fderiv ℝ (coordinateMap i j k l) w z := by
  obtain ⟨hw0,b,hb,_,hbval,hn⟩ := coordinate_data i j k l w hw
  have hP := ((analytic_parameter k w hw0).differentiableAt (by simp)).hasFDerivAt
  have hM := ((AnalyticAtlas.analytic_move i j _ hn).differentiableAt (by simp)).hasFDerivAt
  have hco := analytic_coordinate l b hb
  rw [hbval] at hco
  have hC := (hco.differentiableAt (by simp)).hasFDerivAt
  have h1 := (GlobalReflection.ambient_derivative i (parameter k w)).comp w
    (hP.restrictScalars ℝ)
  have h2 := (hM.restrictScalars ℝ).comp w h1
  have h3 := (hC.restrictScalars ℝ).comp w h2
  have hev : coordinateMap i j k l =ᶠ[𝓝 w]
      (fun t => coordinate l (AnalyticAtlas.move i j (GlobalReflection.ambient i (parameter k t)))) := by
    filter_upwards [(coordinateDomain_open i j k l).mem_nhds hw] with t ht
    exact coordinate_formula i j k l t ht
  rw [(h3.congr_of_eventuallyEq hev).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [show I * z = I • z from rfl, ContinuousLinearMap.map_smul, ambient_conj,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- The conjugate-linear coefficient of the reflection transition. -/
def derivative (i j : Bool) (k l : Kind) (w : ℂ) : ℂ := fderiv ℝ (coordinateMap i j k l) w 1

theorem fderiv_formula (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l)
    (z : ℂ) : fderiv ℝ (coordinateMap i j k l) w z = derivative i j k l w * conj z :=
  conj_linear_apply _ (fderiv_conj i j k l w hw) z

theorem domain_mem (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : GlobalReflection.reflection p ∈ (chart j l).source) :
    chart i k p ∈ coordinateDomain i j k l := by
  refine ⟨(chart i k).map_source hp, ?_⟩
  change GlobalReflection.reflection ((chart i k).symm (chart i k p)) ∈ (chart j l).source
  rw [(chart i k).left_inv hp]
  exact hq

/-- Chart coordinates of the actual differential: `D · conj (coordinates v)`. -/
theorem differential_formula (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : GlobalReflection.reflection p ∈ (chart j l).source) (v : TangentSpace C p) :
    LocalConformalFrame.coordinates j l (GlobalReflection.reflection p) hq (differential p v) =
      derivative i j k l (chart i k p) * conj (LocalConformalFrame.coordinates i k p hp v) := by
  rw [differential_coordinates i j k l p hp hq v,
    fderiv_formula i j k l _ (domain_mem i j k l p hp hq)]

/-! ### The SAME-G density law -/

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

theorem reflection_mdiff (p : Space) : MDifferentiableAt C C GlobalReflection.reflection p :=
  (global_analytic.mdifferentiable (by simp)) p

variable (G : WPNativeBolzaEvaluation.Geometry)

include G in
theorem reflection_real_mdiff (p : Space) :
    MDifferentiableAt P P GlobalReflection.reflection p :=
  (T3NativeWPReflection.realDiffeomorph G).contMDiff.mdifferentiable (by simp) p

/-- The reflection is an isometry of `G.metric` in the complex model (derived). -/
theorem reflection_complex_isometry (p : Space) (v w : TangentSpace C p) :
    G.metric.g.inner (GlobalReflection.reflection p)
      (mfderiv C C GlobalReflection.reflection p v)
      (mfderiv C C GlobalReflection.reflection p w) = G.metric.g.inner p v w :=
  GeneratorDensityInvariant.complex_isometry (gC := G.metric) GlobalReflection.reflection p
    (reflection_mdiff p) (reflection_real_mdiff G p) (T3NativeWPReflection.metric G p) v w

/-- The density law for the actual densities under the reflection. -/
theorem density_law (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : GlobalReflection.reflection p ∈ (chart j l).source) :
    G.rho i k ⟨p, hp⟩ =
      G.rho j l ⟨GlobalReflection.reflection p, hq⟩ * ‖derivative i j k l (chart i k p)‖ ^ 2 := by
  have h1 := LocalMaximalityCurveCoefficient.rho_unit (g0 := G.metric)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled i k ⟨p, hp⟩
  have h2 := reflection_complex_isometry G p (LocalConformalFrame.frame i k p hp 1 0)
    (LocalConformalFrame.frame i k p hp 1 0)
  have h3 := G.assembled (GlobalReflection.reflection p)
    (mfderiv C C GlobalReflection.reflection p (LocalConformalFrame.frame i k p hp 1 0))
    (mfderiv C C GlobalReflection.reflection p (LocalConformalFrame.frame i k p hp 1 0))
  rw [FrameChange.assembledMetric_in_chart _ _ G.compatible j l _ hq,
    LocalConformalFrame.metric_apply] at h3
  have hc : LocalConformalFrame.coordinates j l (GlobalReflection.reflection p) hq
      (mfderiv C C GlobalReflection.reflection p (LocalConformalFrame.frame i k p hp 1 0)) =
      derivative i j k l (chart i k p) := by
    have h := differential_formula i j k l p hp hq (LocalConformalFrame.frame i k p hp 1 0)
    rw [LocalConformalFrame.coordinates_frame] at h
    change LocalConformalFrame.coordinates j l (GlobalReflection.reflection p) hq
      (differential p (LocalConformalFrame.frame i k p hp 1 0)) = _
    rw [h]
    simp [Complex.coe_orthonormalBasisOneI]
  rw [hc, real_inner_self_eq_norm_sq] at h3
  rw [h1, ← h2, h3]

include G in
theorem derivative_ne_zero (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : GlobalReflection.reflection p ∈ (chart j l).source) :
    derivative i j k l (chart i k p) ≠ 0 := by
  intro h0
  have hr := density_law G i j k l p hp hq
  rw [h0, norm_zero] at hr
  have hpos := G.positive i k ⟨p, hp⟩
  rw [hr] at hpos
  simp at hpos

/-- The covector law with `anti = true` in ONE chart pair, for the actual densities. -/
theorem coefficient_law (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : GlobalReflection.reflection p ∈ (chart j l).source) (v : TangentSpace C p) :
    LocalMaximalityCurveCoefficient.localCoefficient G.rho i k p hp v =
      conj (LocalMaximalityCurveCoefficient.localCoefficient G.rho j l
          (GlobalReflection.reflection p) hq (mfderiv C C GlobalReflection.reflection p v)) *
        GeneratorTransport.pullPhase (conj (derivative i j k l (chart i k p))) := by
  have hr := density_law G i j k l p hp hq
  have hD := derivative_ne_zero G i j k l p hp hq
  unfold LocalMaximalityCurveCoefficient.localCoefficient
  change _ = conj (((Real.sqrt (G.rho j l ⟨GlobalReflection.reflection p, hq⟩) / 2 : ℝ) : ℂ) *
      conj (LocalConformalFrame.coordinates j l (GlobalReflection.reflection p) hq
        (differential p v))) * _
  rw [differential_formula i j k l p hp hq v]
  rw [coefficient_anti (LocalConformalFrame.coordinates i k p hp v)
    (derivative i j k l (chart i k p)) _ _ hD (G.positive _ _ _).le hr]
  unfold GeneratorTransport.pullPhase
  rw [Complex.norm_conj]

include G in
theorem phase_unit (i j : Bool) (k l : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (hq : GlobalReflection.reflection p ∈ (chart j l).source) :
    normSq (GeneratorTransport.pullPhase (conj (derivative i j k l (chart i k p)))) = 1 :=
  GeneratorTransport.pullPhase_unit _ (by
    simpa using derivative_ne_zero G i j k l p hp hq)

end Bolza.ReflectionChartTransport

run_cmd do
  for n in [``Bolza.ReflectionChartTransport.conj_linear_apply,
      ``Bolza.ReflectionChartTransport.comp_conj_linear,
      ``Bolza.ReflectionChartTransport.coefficient_anti,
      ``Bolza.ReflectionChartTransport.ambient_conj,
      ``Bolza.ReflectionChartTransport.fderiv_conj,
      ``Bolza.ReflectionChartTransport.derivative,
      ``Bolza.ReflectionChartTransport.fderiv_formula,
      ``Bolza.ReflectionChartTransport.domain_mem,
      ``Bolza.ReflectionChartTransport.differential_formula,
      ``Bolza.ReflectionChartTransport.reflection_mdiff,
      ``Bolza.ReflectionChartTransport.reflection_real_mdiff,
      ``Bolza.ReflectionChartTransport.reflection_complex_isometry,
      ``Bolza.ReflectionChartTransport.density_law,
      ``Bolza.ReflectionChartTransport.derivative_ne_zero,
      ``Bolza.ReflectionChartTransport.coefficient_law,
      ``Bolza.ReflectionChartTransport.phase_unit] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.ReflectionChartTransport.conj_linear_apply
#print axioms Bolza.ReflectionChartTransport.comp_conj_linear
#print axioms Bolza.ReflectionChartTransport.coefficient_anti
#print axioms Bolza.ReflectionChartTransport.ambient_conj
#print axioms Bolza.ReflectionChartTransport.fderiv_conj
#print axioms Bolza.ReflectionChartTransport.derivative
#print axioms Bolza.ReflectionChartTransport.fderiv_formula
#print axioms Bolza.ReflectionChartTransport.domain_mem
#print axioms Bolza.ReflectionChartTransport.differential_formula
#print axioms Bolza.ReflectionChartTransport.reflection_mdiff
#print axioms Bolza.ReflectionChartTransport.reflection_real_mdiff
#print axioms Bolza.ReflectionChartTransport.reflection_complex_isometry
#print axioms Bolza.ReflectionChartTransport.density_law
#print axioms Bolza.ReflectionChartTransport.derivative_ne_zero
#print axioms Bolza.ReflectionChartTransport.coefficient_law
#print axioms Bolza.ReflectionChartTransport.phase_unit

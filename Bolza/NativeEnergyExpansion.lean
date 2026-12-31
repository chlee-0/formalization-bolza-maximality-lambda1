/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeFullEnergy
public import Bolza.HigherEnergy
public import Bolza.LocalMaximalityCurveCoefficient
public import Bolza.T3QuadraticDictionary

/-! Exact energy expansion of a native member form (the content behind `hKs` and `hP`).

The Region II consumer (`TraceAssembledNative`, `NativeRegionTwoAssembled`) takes the member energy
`K` with `hKs : K = D₀ + P` and `hP : P = Qa + Qb + Qc + Rl + Rr`. The member producer
(`NativeFamilyAssembly`, `NativeTempleSourceScaled`) gives `K = Dh.compl₁₂ Fm Fm`, symmetric, with
`Dh (Fm u) (Fm v) = ∫ Kraw u v`, where `Kraw` is the actual inverse deformed metric of the native
Beltrami field of the direction `(x, y)` on the native gradients.

* `kraw_density`: pointwise, `Kraw u u p = NonlinearEnergy.density (nativeMu p) (RAW (GRAD u) p)`
  (`LocalMaximalityCurveCoefficient.coefficient_nonlinear` with `T3QuadraticDictionary.mu_compatible`,
  `G.compatible`, `G.assembled`).
* `kraw_expansion`: for ANY symmetric bilinear `K` on `H0` with `K u u = ∫ Kraw u u` and ANY
  full-H1 gradient map `D` with `D u = RAW (GRAD u)` a.e. and `integralForm D = D₀`, and the
  selected coefficient bounded by `k < 1`:
  `K = D₀ + l2Form + HigherEnergy.quadratic + HigherEnergy.cubic + HigherEnergy.quartic`
  (`NonlinearForm.deformed_energy`, polarization, `HigherEnergy.form_decomposition`). This is the
  identity proved inside `T3NativeDeformedEnergy.transport`, now independent of the member
  isomorphism, so it applies to the `Fm` of the family producer.
* `kraw_split`: the same with `P := l2Form + quadratic + cubic + quartic`, in the shape of `hKs`
  and `hP` with `Qa := l2Form`, `Qb := quadratic`, `Qc := cubic`, `Rl := quartic`, `Rr := 0`.

Here `nativeMu G x y` is the selected coefficient of the actual native field; for a family member
the caller passes its coefficient direction. Not here: the remaining Region II identifications
(`hQa` on the actual frame, the cubic/quadratic covariance, the row bounds for `Rl`, `Rr`) and all
numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Bolza.NativeEnergyExpansion
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate
open GluedCurve WPNativeBolzaEvaluation

local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "D0" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "NG" => ThinPartSourceH1.scalarNormedGroup G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "NS" => ThinPartSourceH1.scalarNormedSpace G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "IP" => ThinPartSourceH1.scalarInnerProduct G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A


/-- The actual inverse deformed metric on two native gradients. -/
def kraw (x y : Fin 3 → ℝ) : letI := gR; letI : NormedAddCommGroup H0 := NG;
    letI : NormedSpace ℝ H0 := NS; H0 → H0 → Space → ℝ := by
  letI := gR
  letI : NormedAddCommGroup H0 := NG
  letI : NormedSpace ℝ H0 := NS
  exact fun u v p => FrameChange.assembledMetric MeasurableFrame.canonicalCover G.rho p
    (InverseMetric.actual (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)) MeasurableFrame.canonicalCover p
      (LocalMaximalityModelMetric.tangentEquiv p (GRAD u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (GRAD v p))

/-- Pointwise: the diagonal of `kraw` is the deformed energy density of the raw coefficient. -/
theorem kraw_density (x y : Fin 3 → ℝ) : letI := gR; letI : NormedAddCommGroup H0 := NG;
    letI : NormedSpace ℝ H0 := NS;
    ∀ (u : H0) (p : Space),
      kraw G A x y u u p = NonlinearEnergy.density (T3NativeFullEnergy.nativeMu G x y p) (RAW (GRAD u) p) := by
  letI := gR
  letI : NormedAddCommGroup H0 := NG
  letI : NormedSpace ℝ H0 := NS
  intro u p
  letI := G.metric
  exact ((LocalMaximalityCurveCoefficient.coefficient_nonlinear MeasurableFrame.canonicalCover
    G.rho G.compatible G.assembled (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y))
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
    (fun q => LocalMaximalityModelMetric.tangentEquiv q (GRAD u q)) p).trans
      (G.assembled p _ _)).symm

/-- Exact expansion of ANY symmetric form whose diagonal is the integral of `kraw`. -/
theorem kraw_expansion (x y : Fin 3 → ℝ) : letI := gR; letI : NormedAddCommGroup H0 := NG;
    letI : NormedSpace ℝ H0 := NS; letI : InnerProductSpace ℝ H0 := IP;
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (hD : ∀ u, MemLp (D u) 2 mu0),
    (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
    (∀ u v, NonlinearForm.integralForm mu0 D hD u v = D0 u v) →
    ∀ (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
      (hmu : AEStronglyMeasurable (T3NativeFullEnergy.nativeMu G x y) mu0)
      (hm : ∀ᵐ p ∂mu0, ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ k)
      (K : H0 →ₗ[ℝ] H0 →ₗ[ℝ] ℝ),
    (∀ u v, K u v = K v u) →
    (∀ u, K u u = ∫ p, kraw G A x y u u p ∂mu0) →
    ∀ u v, K u v = D0 u v + GradientForm.l2Form mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hmu hm u v +
      HigherEnergy.quadratic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v +
      HigherEnergy.cubic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v +
      HigherEnergy.quartic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm u v := by
  letI := gR
  letI : NormedAddCommGroup H0 := NG
  letI : NormedSpace ℝ H0 := NS
  letI : InnerProductSpace ℝ H0 := IP
  intro D hD hAE hbaseD k hk hk1 hmu hm K hKsym hKraw
  let nl := NonlinearForm.integralForm mu0 (NonlinearForm.deformedGradient D (T3NativeFullEnergy.nativeMu G x y))
    (NonlinearForm.deformed_memLp D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm)
  have hdiag (u : H0) : K u u = nl u u := by
    have hDensity : (∫ p, kraw G A x y u u p ∂mu0) =
        NonlinearEnergy.energy mu0 (T3NativeFullEnergy.nativeMu G x y) (D u) := by
      unfold NonlinearEnergy.energy
      apply integral_congr_ae
      filter_upwards [hAE u] with p hp
      rw [kraw_density G A x y u p, hp]
    have hNl : nl u u = NonlinearEnergy.energy mu0 (T3NativeFullEnergy.nativeMu G x y) (D u) :=
      (NonlinearForm.integralForm_diag mu0 (NonlinearForm.deformedGradient D (T3NativeFullEnergy.nativeMu G x y))
        (NonlinearForm.deformed_memLp D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm) u).trans
          (NonlinearForm.deformed_energy D (T3NativeFullEnergy.nativeMu G x y) k hk1 hm u)
    rw [hKraw u, hDensity, hNl]
  have hpol (u v : H0) : K u v = nl u v := by
    have hx := hdiag (u + v)
    simp only [map_add, LinearMap.add_apply] at hx
    rw [hKsym v u, NonlinearForm.integralForm_symm mu0
      (NonlinearForm.deformedGradient D (T3NativeFullEnergy.nativeMu G x y)) _ v u] at hx
    have hu := hdiag u
    have hv := hdiag v
    linarith
  intro u v
  rw [hpol u v]
  have hd := congrArg (fun b : H0 →ₗ[ℝ] H0 →ₗ[ℝ] ℝ => b u v)
    (HigherEnergy.form_decomposition mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm)
  change nl u v = NonlinearForm.integralForm mu0 D hD u v +
    GradientForm.l2Form mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hmu hm u v +
    HigherEnergy.quadratic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v +
    HigherEnergy.cubic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v +
    HigherEnergy.quartic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm u v at hd
  rw [hd, hbaseD u v]

/-- `hKs`/`hP` shape: `K = D₀ + P` with `P = Qa + Qb + Qc + Rl + Rr`, `Rr = 0`. -/
theorem kraw_split (x y : Fin 3 → ℝ) : letI := gR; letI : NormedAddCommGroup H0 := NG;
    letI : NormedSpace ℝ H0 := NS; letI : InnerProductSpace ℝ H0 := IP;
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (hD : ∀ u, MemLp (D u) 2 mu0),
    (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
    (∀ u v, NonlinearForm.integralForm mu0 D hD u v = D0 u v) →
    ∀ (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
      (hmu : AEStronglyMeasurable (T3NativeFullEnergy.nativeMu G x y) mu0)
      (hm : ∀ᵐ p ∂mu0, ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ k)
      (K : H0 →ₗ[ℝ] H0 →ₗ[ℝ] ℝ),
    (∀ u v, K u v = K v u) →
    (∀ u, K u u = ∫ p, kraw G A x y u u p ∂mu0) →
    (∀ u v, K u v = D0 u v + (GradientForm.l2Form mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hmu hm +
        HigherEnergy.quadratic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm +
        HigherEnergy.cubic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm +
        HigherEnergy.quartic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm + 0) u v) ∧
      (∀ u v, GradientForm.l2Form mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hmu hm u v = GradientForm.l2Form mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hmu hm v u) ∧
      (∀ u v, HigherEnergy.quadratic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v = HigherEnergy.quadratic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm v u) ∧
      (∀ u v, HigherEnergy.cubic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v = HigherEnergy.cubic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm v u) ∧
      (∀ u v, HigherEnergy.quartic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm u v = HigherEnergy.quartic mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm v u) := by
  letI := gR
  letI : NormedAddCommGroup H0 := NG
  letI : NormedSpace ℝ H0 := NS
  letI : InnerProductSpace ℝ H0 := IP
  intro D hD hAE hbaseD k hk hk1 hmu hm K hKsym hKraw
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
  · rw [kraw_expansion G A x y D hD hAE hbaseD k hk hk1 hmu hm K hKsym hKraw u v]
    simp only [LinearMap.add_apply, LinearMap.zero_apply]
    ring
  · exact FormPullback.variation_symm mu0 (T3NativeFullEnergy.nativeMu G x y) (D u) (D v)
  · exact HigherEnergy.quadratic_symm mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v
  · exact HigherEnergy.cubic_symm mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hmu hm u v
  · exact HigherEnergy.quartic_symm mu0 D hD (T3NativeFullEnergy.nativeMu G x y) k hk hk1 hmu hm u v

end Bolza.NativeEnergyExpansion

run_cmd do
  for n in [``Bolza.NativeEnergyExpansion.kraw, ``Bolza.NativeEnergyExpansion.kraw_density,
      ``Bolza.NativeEnergyExpansion.kraw_expansion, ``Bolza.NativeEnergyExpansion.kraw_split] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeEnergyExpansion.kraw_density
#print axioms Bolza.NativeEnergyExpansion.kraw_expansion
#print axioms Bolza.NativeEnergyExpansion.kraw_split

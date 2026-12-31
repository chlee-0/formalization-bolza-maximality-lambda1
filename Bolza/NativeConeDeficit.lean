/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeFamilyDirection
public import Bolza.LocalMaximalitySourceCanonicalConstant
public import Bolza.LocalMaximalitySourceShifted
public import Bolza.ConeMass
public import Bolza.ConeMeanBudget

/-! The source cone estimate on the actual native cone mass and energy.

The atlas area and the integral of the member's mass density are named
identifications. All terms use one reference geometry, one coefficient,
and one trial vector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option Elab.async false

namespace Bolza.NativeConeDeficit

open Complex Set Topology Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace BigOperators
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ConePatternBounds ConeCubicBounds ConeAssembly

private theorem frame_eval {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : LinearMap.BilinForm ℝ V) (F : Fin 3 → V) (e : Fin 3 → ℝ) :
    quadraticEval (fun i j => L (F i) (F j)) e =
      L (∑ i, e i • F i) (∑ j, e j • F j) := by
  symm
  rw [map_sum L, LinearMap.sum_apply]
  unfold quadraticEval
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul L, LinearMap.smul_apply, smul_eq_mul, map_sum (L (F i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  ring

private theorem sqNorm_scaled (s : ℝ) (x : Fin 3 → ℝ) :
    sqNorm (s • T3Corrector.DT x) = s ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, NativeFamilyDirection.DT_sq, Finset.mul_sum]

private theorem sqrt_sqNorm_scaled (s : ℝ) (hs : 0 ≤ s) (x : Fin 3 → ℝ) :
    √(sqNorm (s • T3Corrector.DT x)) = s * √(sqNorm x) := by
  rw [sqNorm_scaled, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

variable (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle
  G.projection G.localDiffeo HG (T3NativeWPCover.surjective G)
local notation "finVol" => LocalMaximalityModelSourceTrial.finite_volume (gC := G.metric)
  G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
local notation "wpScale" => √(T3NativeWPUnits.weight G)

/-- Transport the single numerical area premise to the source measure. -/
theorem native_area_four_pi
    (hAtlasArea : (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real univ = 4 * Real.pi) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (mu0).real univ = 4 * Real.pi := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  change (LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint
    G.quotient).real univ = _
  rw [WPNativeBolzaEvaluation.native_area G, hAtlasArea]

private theorem native_gradient_energy :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (u : H0), D u =ᵐ[mu0] RAW (GRAD u) →
      GradientForm.energy mu0 (D u) = D0n u u := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro D u hD
  obtain ⟨D', -, hD'raw, hD'energy, -⟩ := T3NativeFullEnergy.admission G A
  calc
    _ = GradientForm.energy mu0 (D' u) := by
      unfold GradientForm.energy
      congr 1
      apply integral_congr_ae
      filter_upwards [hD.trans (hD'raw u).symm] with p hp
      rw [hp]
    _ = _ := hD'energy u

/-- The cone expansion with the actual native constant and mass. -/
theorem native_deficit_expansion
    (hAtlasArea : (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real univ = 4 * Real.pi)
    (s lam : ℝ) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    letI : IsFiniteMeasure mu0 := finVol
    ∀ (E : H0 →ₗ[ℝ] (Space → ℝ)) (hE : ∀ v, MemLp (E v) 2 mu0),
    (∀ v, E v =ᵐ[mu0] sv v) →
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (hD : ∀ v, MemLp (D v) 2 mu0)
      (mu : Space → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
      (hmu : AEStronglyMeasurable mu mu0) (hm : ∀ᵐ p ∂mu0, ‖mu p‖ ≤ k) (u : H0),
    D u =ᵐ[mu0] RAW (GRAD u) →
    M0n u u = 1 → M0n one0 u = 0 → D0n u u = lam →
    (∫ p, ConeMass.massDensity mu p ∂mu0) = s ^ 2 →
    let W := ConeMass.form mu0 E hE mu k hk hk1 hm
    let Q₂m := HigherEnergy.quadratic mu0 D hD mu k hk hmu hm + lam • (M0n - W)
    NonlinearEnergy.energy mu0 mu (D u) - lam * SchurMass.form W one0 u u =
      GradientForm.l2Form mu0 D hD mu k hmu hm u u + Q₂m u u +
        HigherEnergy.cubic mu0 D hD mu k hk hmu hm u u +
        HigherEnergy.quartic mu0 D hD mu k hk hk1 hmu hm u u +
        lam * (∫ p, ConeMass.massDensity mu p * E u p ∂mu0) ^ 2 / (4 * Real.pi - s ^ 2) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : IsFiniteMeasure mu0 := finVol
  intro E hE hEae D hD mu k hk hk1 hmu hm u hDraw hnorm hmean heig hmass
  have hW₀ (v v' : H0) : MassWeak.mass mu0 E hE v v' = M0n v v' := by
    rw [MassWeak.mass_apply, LocalMaximalitySourceShifted.mass_integral]
    apply integral_congr_ae
    filter_upwards [hEae v, hEae v'] with p hp hp'
    rw [hp, hp']
  have hone : ∀ᵐ p ∂mu0, E one0 p = 1 :=
    (hEae one0).trans (LocalMaximalitySourceCanonicalConstant.one_value G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A)
  have hArea := native_area_four_pi G hAtlasArea
  have hAreaPos : 0 < (mu0).real univ := by rw [hArea]; positivity
  have hEnergy := (native_gradient_energy G A D u hDraw).trans heig
  have h := ConeMass.deficit_expansion mu0 E hE mu k hk hk1 hmu hm D hD hAreaPos one0 hone u
    ((hW₀ u u).trans hnorm) ((hW₀ one0 u).trans hmean) lam hEnergy
  rw [hArea, hmass] at h
  have hDiff : M0n u u - ConeMass.form mu0 E hE mu k hk hk1 hm u u =
      ∫ p, ConeMass.massDensity mu p * (E u p) ^ 2 ∂mu0 := by
    rw [ConeMass.form_difference mu0 E hE mu k hk hk1 hmu hm u u, hW₀, sub_sub_cancel]
    simp only [pow_two, mul_assoc]
  have hQ₁ : GradientForm.l2Form mu0 D hD mu k hmu hm u u =
      FormPullback.variation mu0 mu (D u) (D u) := rfl
  dsimp only
  rw [h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hDiff, hQ₁]
  ring

/-- The native deficit uses the absolute weighted mean of the same trial column. -/
theorem native_cone_deficit_of_mean_bound
    (hAtlasArea : (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real univ = 4 * Real.pi)
    (x' y' x y : Fin 3 → ℝ) (t s r S cB η lam Λplus ΛA Λ₃ ε₂ ε₃ βb : ℝ)
    (ht : 0 < t) (htCap : t ≤ r / wpScale) (hsEq : s = wpScale * t)
    (hx : x = s • T3Corrector.DT x') (hy : y = s • T3Corrector.DT y')
    (hunit : sqNorm x' + sqNorm y' = 1)
    (hcone : η * √(sqNorm x') ≤ √(sqNorm y'))
    (hS : 0 < S) (hr : r < 1 / S) (hrArea : r ^ 2 < 4 * Real.pi)
    (hη : 0 ≤ η) (hcB : 0 ≤ cB) (hLamCap : lam ≤ Λplus)
    (hA₂ : 0 ≤ ΛA + ε₂) (hA₃ : 0 ≤ Λ₃ + ε₃)
    (a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃ : ℝ) (trial₂ trial₃ : ℝ)
    (hQuadGap : 0 ≤ a₂ - b₂ - 2 * |c₂|) (hQuadCap : a₂ ≤ ΛA)
    (hc₃ : 0 < c₃) (hab₃ : 0 < a₃ - b₃ - c₃) (ha₃ : a₃ < 0)
    (hconc : 3 * (-(b₃ + c₃) - (-a₃)) < 2 * -(b₃ + c₃)) (hdh : 0 < d₃ + 2 * h₃)
    (hMixed : (max |d₃| |h₃| + 2 * |b₃|) / √3 ≤ 702 / 1000)
    (hPure : (d₃ + 2 * h₃ + 4 * (-(b₃ + c₃)) + 2 * (-a₃)) / (3 * √3) ≤ 231 / 1000)
    (hCubCap : (331 / 1000 : ℝ) ≤ Λ₃)
    (hgate : sourceGate cB η (ΛA + ε₂) (Λ₃ + ε₃) S Λplus lam βb r < 0) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    letI : IsFiniteMeasure mu0 := finVol
    ∀ (E : H0 →ₗ[ℝ] (Space → ℝ)) (hE : ∀ v, MemLp (E v) 2 mu0),
    (∀ v, E v =ᵐ[mu0] sv v) →
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (hD : ∀ v, MemLp (D v) 2 mu0)
      (mu : Space → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1), k ≤ S * s →
    ∀ (hmu : AEStronglyMeasurable mu mu0) (hm : ∀ᵐ p ∂mu0, ‖mu p‖ ≤ k)
      (F : Fin 3 → H0) (e : Fin 3 → ℝ) (u : H0),
    mu = T3NativeFullEnergy.nativeMu G x y →
    u = (∑ i, e i • F i) →
    sqNorm e = 1 →
    D u =ᵐ[mu0] RAW (GRAD u) →
    M0n u u = 1 → M0n one0 u = 0 → D0n u u = lam →
    ∀ (_hMassWP : (∫ p, ConeMass.massDensity
        (t • NativeDirectionSphere.sphereDir NU (fun i => I • NU i) x' y') p ∂mu0) = s ^ 2)
      (_hSplit : GradientForm.l2Form mu0 D hD mu k hmu hm u u ≤ -cB * √(sqNorm y))
      (_hQuadPattern : trial₂ = quadraticEval (quadraticMatrix a₂ b₂ c₂ (signedCycle (T3Corrector.DT x)) +
        quadraticMatrix a₂ b₂ c₂ (signedCycle (T3Corrector.DT y))) e)
      (_hQuadTransfer : HigherEnergy.quadratic mu0 D hD mu k hk hmu hm u u +
        lam * (M0n u u - ConeMass.form mu0 E hE mu k hk hk1 hm u u) ≤ trial₂ + ε₂ * s ^ 2)
      (_hCubPattern : trial₃ = quadraticEval
        (cubicMatrix a₃ b₃ c₃ d₃ h₃ (T3Corrector.DT x) (T3Corrector.DT y) + cubicMatrix a₃ b₃ c₃ d₃ h₃ (T3Corrector.DT y) (T3Corrector.DT y)) e)
      (_hCubTransfer : HigherEnergy.cubic mu0 D hD mu k hk hmu hm u u ≤ trial₃ + ε₃ * s ^ 3)
      (_hMeanBound : |∫ p, ConeMass.massDensity mu p * E u p ∂mu0| ≤ βb * s ^ 2),
    NonlinearEnergy.energy mu0 mu (D u) -
      lam * SchurMass.form (ConeMass.form mu0 E hE mu k hk hk1 hm) one0 u u < 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : IsFiniteMeasure mu0 := finVol
  intro E hE hEae D hD mu k hk hk1 hkS hmu hm F e u hmuNative hu he hDraw hnorm hmean0 heig
    hMassWP hSplit hQuadPattern hQuadTransfer hCubPattern hCubTransfer hMeanBound
  let Φ : (Fin 3 → ℝ) → H0 := fun v => ∑ i, v i • F i
  have hΦ : Φ e = u := hu.symm
  let W := ConeMass.form mu0 E hE mu k hk hk1 hm
  let Q₁ := GradientForm.l2Form mu0 D hD mu k hmu hm
  let Q₂m := HigherEnergy.quadratic mu0 D hD mu k hk hmu hm + lam • (M0n - W)
  let Q₃ := HigherEnergy.cubic mu0 D hD mu k hk hmu hm
  let b : H0 → ℝ := fun v => ∫ p, ConeMass.massDensity mu p * E v p ∂mu0
  have hscale := T3NativeWPUnits.scale_pos G
  have hs : 0 < s := by rw [hsEq]; exact mul_pos hscale ht
  have hsr : s ≤ r := by simpa only [hsEq, mul_comm] using (le_div_iff₀ hscale).mp htCap
  have hsize : s ^ 2 = sqNorm x + sqNorm y := by
    rw [hx, hy, sqNorm_scaled, sqNorm_scaled, ← mul_add, hunit, mul_one]
  have hcone' : η * √(sqNorm x) ≤ √(sqNorm y) := by
    rw [hx, hy, sqrt_sqNorm_scaled s hs.le x', sqrt_sqNorm_scaled s hs.le y']
    calc
      _ = s * (η * √(sqNorm x')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcone hs.le
  have hmuEq : mu = t • NativeDirectionSphere.sphereDir NU (fun i => I • NU i) x' y' := by
    rw [hmuNative, hx, hy, hsEq]
    simpa only [mul_comm t wpScale] using (NativeFamilyDirection.family_of_direction G x' y' t ht.le).1
  have hMass : (∫ p, ConeMass.massDensity mu p ∂mu0) = s ^ 2 :=
    (congrArg (fun ν => ∫ p, ConeMass.massDensity ν p ∂mu0) hmuEq).trans hMassWP
  have hEnergy := (native_gradient_energy G A D u hDraw).trans heig
  have hLam0 : 0 ≤ lam := by
    rw [← hEnergy]
    exact GradientForm.energy_nonneg mu0 (D u)
  have hUp := hLam0.trans hLamCap
  have hDen : 0 < 1 - S * s := by
    have hSr : S * r < 1 := by simpa only [mul_comm] using (lt_div_iff₀ hS).mp hr
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hsr hS.le).trans_lt hSr)
  let Q₄ := HigherEnergy.quartic mu0 D hD mu k hk hk1 hmu hm
  have hQ₄ : Q₄ u u ≤ 2 * S ^ 4 * Λplus * s ^ 4 / (1 - S * s) := by
    have hcoef : 2 * k ^ 4 / (1 - k) ≤ 2 * (S * s) ^ 4 / (1 - S * s) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hkS 4) (by positivity))
        (sub_nonneg.mpr hk1.le)).trans
        (div_le_div_of_nonneg_left (by positivity) hDen (sub_le_sub_left hkS 1))
    have hbound := HigherEnergy.quartic_bound mu0 D hD mu k hk hk1 hmu hm u
    rw [hEnergy] at hbound
    calc
      _ ≤ (2 * k ^ 4 / (1 - k)) * lam := hbound
      _ ≤ (2 * (S * s) ^ 4 / (1 - S * s)) * Λplus :=
        mul_le_mul hcoef hLamCap hLam0 (by positivity)
      _ = _ := by ring
  let B : Fin 3 → Fin 3 → ℝ := fun i j => Q₁ (F i) (F j)
  let M₂ : Fin 3 → Fin 3 → ℝ := fun i j => Q₂m (F i) (F j)
  let M₃ : Fin 3 → Fin 3 → ℝ := fun i j => Q₃ (F i) (F j)
  have hB : quadraticEval B e = Q₁ u u :=
    (frame_eval Q₁ F e).trans (congrArg (fun v => Q₁ v v) hΦ)
  have hM₂ : quadraticEval M₂ e = Q₂m u u :=
    (frame_eval Q₂m F e).trans (congrArg (fun v => Q₂m v v) hΦ)
  have hM₃ : quadraticEval M₃ e = Q₃ u u :=
    (frame_eval Q₃ F e).trans (congrArg (fun v => Q₃ v v) hΦ)
  have hQuad : Q₂m u u ≤ trial₂ + ε₂ * s ^ 2 := by
    simpa only [Q₂m, W, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      using hQuadTransfer
  -- The coefficient uses x and y. The three table patterns use the corresponding raw directions.
  have hsizeRaw : s ^ 2 = sqNorm (T3Corrector.DT x) + sqNorm (T3Corrector.DT y) := by
    simpa only [ConeMeanBudget.sqNorm_DT] using hsize
  have hconeRaw : η * √(sqNorm (T3Corrector.DT x)) ≤ √(sqNorm (T3Corrector.DT y)) := by
    simpa only [ConeMeanBudget.sqNorm_DT] using hcone'
  have hsplitRaw : quadraticEval B e ≤ -cB * √(sqNorm (T3Corrector.DT y)) := by
    simpa only [ConeMeanBudget.sqNorm_DT] using hB.trans_le hSplit
  have hdef := cone_assembly_of_mean_bound Φ (T3Corrector.DT x) (T3Corrector.DT y)
    e B M₂ M₃ (fun v => Q₄ v v) b
    s r S cB η lam Λplus ΛA Λ₃ ε₂ ε₃ βb a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃
    trial₂ trial₃ hs hsr hS hr hrArea hsizeRaw he hη hconeRaw hcB hLam0 hUp hA₂ hA₃
    hsplitRaw hQuadPattern hQuadGap hQuadCap (hM₂.trans_le hQuad)
    hCubPattern hc₃ hab₃ ha₃ hconc hdh hMixed hPure hCubCap (hM₃.trans_le hCubTransfer)
    (by rw [hΦ]; exact hMeanBound) (by rw [hΦ]; exact hQ₄) hgate
  have hneg : Q₁ u u + Q₂m u u + Q₃ u u + Q₄ u u +
      lam * (b u) ^ 2 / (4 * Real.pi - s ^ 2) < 0 := by
    simpa only [hB, hM₂, hM₃, hΦ] using hdef
  have hfinal : NonlinearEnergy.energy mu0 mu (D u) - lam * SchurMass.form W one0 u u < 0 :=
    (native_deficit_expansion G A hAtlasArea s lam E hE hEae D hD mu k hk hk1 hmu hm u
      hDraw hnorm hmean0 heig hMass).trans_lt hneg
  exact hfinal

/-- The sharpened source gate gives a negative native cone deficit on
the same member and trial vector. The cap is expressed in native size. -/
theorem native_cone_deficit
    (hAtlasArea : (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).real univ = 4 * Real.pi)
    (x' y' x y : Fin 3 → ℝ) (t s r S cB η lam Λplus ΛA Λ₃ ε₂ ε₃ εmean βb : ℝ)
    (ht : 0 < t) (htCap : t ≤ r / wpScale) (hsEq : s = wpScale * t)
    (hx : x = s • T3Corrector.DT x') (hy : y = s • T3Corrector.DT y')
    (hunit : sqNorm x' + sqNorm y' = 1)
    (hcone : η * √(sqNorm x') ≤ √(sqNorm y'))
    (hS : 0 < S) (hr : r < 1 / S) (hrArea : r ^ 2 < 4 * Real.pi)
    (hη : 0 ≤ η) (hcB : 0 ≤ cB) (hLamCap : lam ≤ Λplus)
    (hA₂ : 0 ≤ ΛA + ε₂) (hA₃ : 0 ≤ Λ₃ + ε₃)
    (a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃ hmean : ℝ) (trial₂ trial₃ trialMean : ℝ)
    (hQuadGap : 0 ≤ a₂ - b₂ - 2 * |c₂|) (hQuadCap : a₂ ≤ ΛA)
    (hc₃ : 0 < c₃) (hab₃ : 0 < a₃ - b₃ - c₃) (ha₃ : a₃ < 0)
    (hconc : 3 * (-(b₃ + c₃) - (-a₃)) < 2 * -(b₃ + c₃)) (hdh : 0 < d₃ + 2 * h₃)
    (hMixed : (max |d₃| |h₃| + 2 * |b₃|) / √3 ≤ 702 / 1000)
    (hPure : (d₃ + 2 * h₃ + 4 * (-(b₃ + c₃)) + 2 * (-a₃)) / (3 * √3) ≤ 231 / 1000)
    (hCubCap : (331 / 1000 : ℝ) ≤ Λ₃)
    (hMeanCap : |hmean| ≤ 490 / 1000) (hβb : (490 / 1000 : ℝ) / 2 + εmean ≤ βb)
    (hgate : sourceGate cB η (ΛA + ε₂) (Λ₃ + ε₃) S Λplus lam βb r < 0) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    letI : IsFiniteMeasure mu0 := finVol
    ∀ (E : H0 →ₗ[ℝ] (Space → ℝ)) (hE : ∀ v, MemLp (E v) 2 mu0),
    (∀ v, E v =ᵐ[mu0] sv v) →
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (hD : ∀ v, MemLp (D v) 2 mu0)
      (mu : Space → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1), k ≤ S * s →
    ∀ (hmu : AEStronglyMeasurable mu mu0) (hm : ∀ᵐ p ∂mu0, ‖mu p‖ ≤ k)
      (F : Fin 3 → H0) (e : Fin 3 → ℝ) (u : H0),
    mu = T3NativeFullEnergy.nativeMu G x y →
    u = (∑ i, e i • F i) →
    sqNorm e = 1 →
    D u =ᵐ[mu0] RAW (GRAD u) →
    M0n u u = 1 → M0n one0 u = 0 → D0n u u = lam →
    ∀ (_hMassWP : (∫ p, ConeMass.massDensity
        (t • NativeDirectionSphere.sphereDir NU (fun i => I • NU i) x' y') p ∂mu0) = s ^ 2)
      (_hSplit : GradientForm.l2Form mu0 D hD mu k hmu hm u u ≤ -cB * √(sqNorm y))
      (_hQuadPattern : trial₂ = quadraticEval (quadraticMatrix a₂ b₂ c₂ (signedCycle (T3Corrector.DT x)) +
        quadraticMatrix a₂ b₂ c₂ (signedCycle (T3Corrector.DT y))) e)
      (_hQuadTransfer : HigherEnergy.quadratic mu0 D hD mu k hk hmu hm u u +
        lam * (M0n u u - ConeMass.form mu0 E hE mu k hk hk1 hm u u) ≤ trial₂ + ε₂ * s ^ 2)
      (_hCubPattern : trial₃ = quadraticEval
        (cubicMatrix a₃ b₃ c₃ d₃ h₃ (T3Corrector.DT x) (T3Corrector.DT y) + cubicMatrix a₃ b₃ c₃ d₃ h₃ (T3Corrector.DT y) (T3Corrector.DT y)) e)
      (_hCubTransfer : HigherEnergy.cubic mu0 D hD mu k hk hmu hm u u ≤ trial₃ + ε₃ * s ^ 3)
      (_hMeanPattern : trialMean = dot (meanVector hmean (T3Corrector.DT x) (T3Corrector.DT y)) e)
      (_hMeanTransfer : |(∫ p, ConeMass.massDensity mu p * E u p ∂mu0) - trialMean| ≤ εmean * s ^ 2),
    NonlinearEnergy.energy mu0 mu (D u) -
      lam * SchurMass.form (ConeMass.form mu0 E hE mu k hk hk1 hm) one0 u u < 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : IsFiniteMeasure mu0 := finVol
  intro E hE hEae D hD mu k hk hk1 hkS hmu hm F e u hmuNative hu he hDraw hnorm hmean0 heig
    hMassWP hSplit hQuadPattern hQuadTransfer hCubPattern hCubTransfer hMeanPattern hMeanTransfer
  have hsize : s ^ 2 = sqNorm x + sqNorm y := by
    rw [hx, hy, sqNorm_scaled, sqNorm_scaled, ← mul_add, hunit, mul_one]
  have hmTrial : |trialMean| ≤ (490 / 1000) / 2 * s ^ 2 := by
    obtain ⟨hp, hxy⟩ := mean_pattern hmean (T3Corrector.DT x) (T3Corrector.DT y) e
    rw [he, Real.sqrt_one, mul_one] at hp
    have hsizeRaw : s ^ 2 = sqNorm (T3Corrector.DT x) + sqNorm (T3Corrector.DT y) := by
      simpa only [ConeMeanBudget.sqNorm_DT] using hsize
    rw [← hsizeRaw] at hxy
    have hCap : |hmean| * s ^ 2 / 2 ≤ (490 / 1000) / 2 * s ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hMeanCap (sq_nonneg s)]
    rw [hMeanPattern]
    exact hp.trans (hxy.trans hCap)
  let m : ℝ := ∫ p, ConeMass.massDensity mu p * E u p ∂mu0
  have hmTri : |m| ≤ |m - trialMean| + |trialMean| := by
    simpa only [sub_add_cancel] using abs_add_le (m - trialMean) trialMean
  change |m - trialMean| ≤ εmean * s ^ 2 at hMeanTransfer
  have hMeanBound : |m| ≤ βb * s ^ 2 := by
    linarith only [hmTri, hMeanTransfer, hmTrial, mul_le_mul_of_nonneg_right hβb (sq_nonneg s)]
  exact native_cone_deficit_of_mean_bound G A hAtlasArea x' y' x y t s r S cB η lam
    Λplus ΛA Λ₃ ε₂ ε₃ βb ht htCap hsEq hx hy hunit hcone hS hr hrArea hη hcB hLamCap
    hA₂ hA₃ a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃ trial₂ trial₃
    hQuadGap hQuadCap hc₃ hab₃ ha₃ hconc hdh hMixed hPure hCubCap hgate
    E hE hEae D hD mu k hk hk1 hkS hmu hm F e u hmuNative hu he hDraw hnorm hmean0 heig
    hMassWP hSplit hQuadPattern hQuadTransfer hCubPattern hCubTransfer hMeanBound

run_cmd do
  for n in [``native_area_four_pi, ``native_deficit_expansion, ``native_cone_deficit_of_mean_bound,
      ``native_cone_deficit] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms native_area_four_pi
#print axioms native_deficit_expansion
#print axioms native_cone_deficit_of_mean_bound
#print axioms native_cone_deficit

end Bolza.NativeConeDeficit

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeRotationSector
public import Bolza.NativeSpectralSectorInput
public import Bolza.NativeQuarterAction
public import Bolza.T3NativeGeneratorActionBase
public import Bolza.T3NativeCharacterFrame
public import Bolza.T3NativeBaselineActual

/-! Covariance of the native rotation-sector projection, given the first eigenspace
dimension. The overlap criterion uses a gap supplied on the rotation sector.
Projection onto the first eigenspace preserves rotation covariance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeRotationSectorFrame

open MeasureTheory Bundle GluedCurve
open LocalMaximalitySourceRayleigh GeneratorTransport NativeTraceCovariance NativeRotationSector
open NativeQuarterCovariance (framePerm frameSign)
open scoped ENNReal Manifold ContDiff BigOperators InnerProductSpace

section Form

/-- The scalar commutant: a 3×3 real matrix invariant under the three generator matrices
`ρ(g)` (entry form of `ρ(g) X ρ(g)ᵀ = X`) is scalar. -/
theorem scalar_commutant (X : Fin 3 → Fin 3 → ℝ)
    (hX : ∀ (g : Generator) (i j : Fin 3),
      X i j = trialSign g i * trialSign g j * X (axes g i) (axes g j)) :
    ∀ i j, X i j = if i = j then X 0 0 else 0 := by
  have aR : ∀ i : Fin 3, axes Generator.reciprocal i = i := fun _ => rfl
  have aN : ∀ i : Fin 3, axes Generator.negation i = i := fun _ => rfl
  have aC0 : axes Generator.cycle 0 = 2 := rfl
  have aC1 : axes Generator.cycle 1 = 0 := rfl
  have sR0 : trialSign Generator.reciprocal 0 = -1 := by
    norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX]
  have sR1 : trialSign Generator.reciprocal 1 = 1 := by
    norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX]
  have sR2 : trialSign Generator.reciprocal 2 = -1 := by
    norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnX]
  have sN0 : trialSign Generator.negation 0 = 1 := by
    norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnZ]
  have sN2 : trialSign Generator.negation 2 = -1 := by
    norm_num [trialSign, axes, SphereGeneratorAction.matrix, Octahedral.turnZ]
  have p01 : X 0 1 = 0 := by
    have h := hX Generator.reciprocal 0 1
    rw [aR, aR, sR0, sR1] at h
    linarith
  have p10 : X 1 0 = 0 := by
    have h := hX Generator.reciprocal 1 0
    rw [aR, aR, sR1, sR0] at h
    linarith
  have p12 : X 1 2 = 0 := by
    have h := hX Generator.reciprocal 1 2
    rw [aR, aR, sR1, sR2] at h
    linarith
  have p21 : X 2 1 = 0 := by
    have h := hX Generator.reciprocal 2 1
    rw [aR, aR, sR2, sR1] at h
    linarith
  have p02 : X 0 2 = 0 := by
    have h := hX Generator.negation 0 2
    rw [aN, aN, sN0, sN2] at h
    linarith
  have p20 : X 2 0 = 0 := by
    have h := hX Generator.negation 2 0
    rw [aN, aN, sN2, sN0] at h
    linarith
  have diag : ∀ i, X i i = X (axes Generator.cycle i) (axes Generator.cycle i) := by
    intro i
    have h := hX Generator.cycle i i
    have hs := trialSign_sq Generator.cycle i
    calc X i i = trialSign Generator.cycle i ^ 2 *
          X (axes Generator.cycle i) (axes Generator.cycle i) := by rw [h]; ring
      _ = X (axes Generator.cycle i) (axes Generator.cycle i) := by rw [hs, one_mul]
  have d2 : X 2 2 = X 0 0 := by
    have h := diag 0
    rw [aC0] at h
    exact h.symm
  have d1 : X 1 1 = X 0 0 := by
    have h := diag 1
    rw [aC1] at h
    exact h
  have hoff : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact p01 | exact p10 | exact p12 | exact p21 | exact p02 | exact p20
  have hdiag : ∀ i, X i i = X 0 0 := by
    intro i
    fin_cases i
    · rfl
    · exact d1
    · exact d2
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact hdiag i
  · rw [if_neg hij]
    exact hoff i j hij

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The quadratic form of a triple with a scalar Gram matrix. -/
theorem quad_of_scalar (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : Fin 3 → V) (x : ℝ)
    (hB : ∀ i j, B (T i) (T j) = if i = j then x else 0) (v : Fin 3 → ℝ) :
    B (∑ i, v i • T i) (∑ i, v i • T i) = x * ∑ i, v i ^ 2 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hB,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- If the overlap matrix `a i k = M (E k) (T i)` has trivial left kernel, every `E k` lies in
each submodule that contains the projected triple `proj M E ∘ T`. -/
theorem mem_of_proj_overlap (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E T : Fin 3 → V) (S : Submodule ℝ V)
    (hS : ∀ i, FormTrialProjection.proj M E (T i) ∈ S)
    (hinj : ∀ v : Fin 3 → ℝ, (∀ k, ∑ i, v i * M (E k) (T i) = 0) → v = 0) :
    ∀ k, E k ∈ S := by
  set a : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => M (E k) (T i) with ha
  have hdet : a.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hva⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hv
    apply hinj v
    intro k
    have h := congrFun hva k
    simpa [Matrix.vecMul, dotProduct, ha] using h
  have hinv : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul a (isUnit_iff_ne_zero.mpr hdet)
  have hw : ∀ i, FormTrialProjection.proj M E (T i) = ∑ l, a i l • E l := fun i => rfl
  intro k
  have h1 : ∀ l, ∑ i, a⁻¹ k i * a i l = if k = l then 1 else 0 := by
    intro l
    have h := congrFun (congrFun hinv k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hk : E k = ∑ i, a⁻¹ k i • FormTrialProjection.proj M E (T i) := by
    simp only [hw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hk]
  exact S.sum_mem fun i _ => S.smul_mem _ (hS i)

end Form

attribute [local irreducible] LocalMaximalityCurveMetric.bundle

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "PlaneModel" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => valueLinear G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "M0n" => massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "D0n" => energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "lam" => BolzaSpectralInput.lambdaB G A

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generator laws of a covariant triple are laws of every actual generator action. -/
theorem generator_law :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ T : Fin 3 → H, RhoCovariant G A T → ∀ (g : Generator) (R : H →ₗ[ℝ] H),
      (∀ u, ((sv (R u) : Lp ℝ 2 vol) : Space → ℝ) =ᵐ[vol]
        fun p => (sv u : Space → ℝ) (g.homeomorph p)) →
      ∀ k, R (T k) = trialSign g k • T (axes g k) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro T hT g R hRv k
  obtain ⟨hgen, -⟩ := (rhoCovariant_iff G A T).1 hT
  have hValues (u : H) : val u = sv u := rfl
  refine T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A R (g.homeomorph : Space → Space) hRv
    (T k) (T (axes g k)) (trialSign g k) ?_
  simpa only [hValues] using hgen g k

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The quarter law of a covariant triple is a law of every actual quarter-turn action. -/
theorem quarter_law :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ T : Fin 3 → H, RhoCovariant G A T → ∀ R : H →ₗ[ℝ] H,
      (∀ u, ((sv (R u) : Lp ℝ 2 vol) : Space → ℝ) =ᵐ[vol]
        fun p => (sv u : Space → ℝ) (GlobalQuarter.homeomorph p)) →
      ∀ k, R (T k) = frameSign k • T (framePerm k) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro T hT R hRv k
  obtain ⟨-, hquar⟩ := (rhoCovariant_iff G A T).1 hT
  have hValues (u : H) : val u = sv u := rfl
  refine T3NativeGeneratorAction.law_of_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A R (GlobalQuarter.homeomorph : Space → Space) hRv
    (T k) (T (framePerm k)) (frameSign k) ?_
  simpa only [hValues] using hquar k

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Steps (b), (c): the `M0n`-projection onto an orthonormal eigenframe keeps covariance. -/
theorem proj_covariant_of_finrank
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ E : Fin 3 → H, (∀ i, val (E i) ∈ BolzaSpectralInput.eigenspace G A) →
      (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) →
      ∀ T : Fin 3 → H, RhoCovariant G A T →
      RhoCovariant G A (fun i => FormTrialProjection.proj M0n E (T i)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro E hBasis hON T hT
  have hEig (i : Fin 3) (v : H) : D0n (E i) v = lam * M0n (E i) v := by
    obtain ⟨u, hVal, hWeak⟩ :=
      T3NativeBaselineActual.first_eigen_identity G A (val (E i)) (hBasis i)
    have hu' : u = E i := Subtype.ext hVal
    rw [← hu']
    exact hWeak v
  have hSpan := T3NativeCharacterFrame.native_action_span_of_finrank G A hdim E hBasis hEig hON
  have hValues (u : H) : val u = sv u := rfl
  refine (rhoCovariant_iff G A _).2 ⟨fun g i => ?_, fun i => ?_⟩
  · obtain ⟨R, hRv, hRD, hRM, hRs⟩ := T3NativeGeneratorAction.generator_action G A g
    have hlaw := generator_law G A T hT g R hRv
    have hproj := FormCharacterFrame.proj_law M0n E hON R hRM (hSpan R hRD hRM hRs) T
      (trialSign g) (axes g) hlaw i
    have h := T3NativeGeneratorAction.ae_of_law G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R (g.homeomorph : Space → Space) hRv
      (FormTrialProjection.proj M0n E (T i)) (FormTrialProjection.proj M0n E (T (axes g i)))
      (trialSign g i) hproj
    simpa only [hValues] using h
  · obtain ⟨R, _ch, _hMap, _hAnti, hRv, hRD, hRM, hRs, _hBeltrami, _hGradient⟩ :=
      NativeQuarterAction.quarter_change_full G A
    have hlaw := quarter_law G A T hT R hRv
    have hproj := FormCharacterFrame.proj_law M0n E hON R hRM (hSpan R hRD hRM hRs) T
      frameSign framePerm hlaw i
    have h := T3NativeGeneratorAction.ae_of_law G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A R (GlobalQuarter.homeomorph : Space → Space) hRv
      (FormTrialProjection.proj M0n E (T i)) (FormTrialProjection.proj M0n E (T (framePerm i)))
      (frameSign i) hproj
    simpa only [hValues] using h

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Step (d): the `M0n` and `D0n` Gram matrices of a covariant triple are scalar. -/
theorem covariant_gram :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ T : Fin 3 → H, RhoCovariant G A T →
      (∀ i j, M0n (T i) (T j) = if i = j then M0n (T 0) (T 0) else 0) ∧
      (∀ i j, D0n (T i) (T j) = if i = j then D0n (T 0) (T 0) else 0) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro T hT
  have hM : ∀ (g : Generator) (i j : Fin 3), M0n (T i) (T j) =
      trialSign g i * trialSign g j * M0n (T (axes g i)) (T (axes g j)) := by
    intro g i j
    obtain ⟨R, hRv, -, hRM, -⟩ := T3NativeGeneratorAction.generator_action G A g
    have hlaw := generator_law G A T hT g R hRv
    rw [← hRM (T i) (T j), hlaw i, hlaw j]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hD : ∀ (g : Generator) (i j : Fin 3), D0n (T i) (T j) =
      trialSign g i * trialSign g j * D0n (T (axes g i)) (T (axes g j)) := by
    intro g i j
    obtain ⟨R, hRv, hRD, -, -⟩ := T3NativeGeneratorAction.generator_action G A g
    have hlaw := generator_law G A T hT g R hRv
    rw [← hRD (T i) (T j), hlaw i, hlaw j]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  exact ⟨scalar_commutant (fun i j => M0n (T i) (T j)) hM,
    scalar_commutant (fun i j => D0n (T i) (T j)) hD⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Step (d): under the sector gap at `b > U`, the overlap of a covariant triple with the frame
has trivial left kernel. -/
theorem overlap_injective :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (E T : Fin 3 → H), RhoCovariant G A T → 0 < M0n (T 0) (T 0) →
      ∀ (U b : ℝ), ∑ i, D0n (T i) (T i) ≤ 3 * U * M0n (T 0) (T 0) → U < b →
      (∀ r ∈ rhoSector G A, M0n one0 r = 0 → (∀ i, M0n (E i) r = 0) →
        b * M0n r r ≤ D0n r r) →
      ∀ v : Fin 3 → ℝ, (∀ k, ∑ i, v i * M0n (E k) (T i) = 0) → v = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro E T hT hm U b henergy hUb hgap v hv
  obtain ⟨hMg, hDg⟩ := covariant_gram G A T hT
  have hDd : ∀ i, D0n (T i) (T i) = D0n (T 0) (T 0) := fun i => by rw [hDg i i, if_pos rfl]
  have hsum : ∑ i, D0n (T i) (T i) = 3 * D0n (T 0) (T 0) := by
    rw [Fin.sum_univ_three, hDd 1, hDd 2]
    ring
  have hd : D0n (T 0) (T 0) ≤ U * M0n (T 0) (T 0) := by
    have h3 : 3 * D0n (T 0) (T 0) ≤ 3 * (U * M0n (T 0) (T 0)) := by
      rw [← hsum, ← mul_assoc]
      exact henergy
    exact le_of_mul_le_mul_left h3 (by norm_num)
  have hr : (∑ i, v i • T i) ∈ rhoSector G A :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_of_covariant G A T hT i)
  have hmean : M0n one0 (∑ i, v i • T i) = 0 := sector_mean_zero G A _ hr
  have hE : ∀ k, M0n (E k) (∑ i, v i • T i) = 0 := by
    intro k
    simp only [map_sum, map_smul, smul_eq_mul]
    exact hv k
  have hg := hgap _ hr hmean hE
  rw [quad_of_scalar M0n T _ hMg v, quad_of_scalar D0n T _ hDg v] at hg
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hj' : v j ≠ 0 := hj
  have hq : 0 < ∑ i, v i ^ 2 := by
    have hj2 : 0 < v j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj'))
    have hle : v j ^ 2 ≤ ∑ i, v i ^ 2 :=
      Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
        (Finset.mem_univ j)
    linarith
  have hlt : b * (M0n (T 0) (T 0) * ∑ i, v i ^ 2) < b * (M0n (T 0) (T 0) * ∑ i, v i ^ 2) :=
    calc b * (M0n (T 0) (T 0) * ∑ i, v i ^ 2)
        ≤ D0n (T 0) (T 0) * ∑ i, v i ^ 2 := hg
      _ ≤ (U * M0n (T 0) (T 0)) * ∑ i, v i ^ 2 := mul_le_mul_of_nonneg_right hd hq.le
      _ = U * (M0n (T 0) (T 0) * ∑ i, v i ^ 2) := by ring
      _ < b * (M0n (T 0) (T 0) * ∑ i, v i ^ 2) := mul_lt_mul_of_pos_right hUb (mul_pos hm hq)
  exact lt_irrefl _ hlt

end Bolza.NativeRotationSectorFrame

run_cmd do
  for n in [``Bolza.NativeRotationSectorFrame.scalar_commutant,
      ``Bolza.NativeRotationSectorFrame.quad_of_scalar,
      ``Bolza.NativeRotationSectorFrame.mem_of_proj_overlap,
      ``Bolza.NativeRotationSectorFrame.generator_law,
      ``Bolza.NativeRotationSectorFrame.quarter_law,
      ``Bolza.NativeRotationSectorFrame.proj_covariant_of_finrank,
      ``Bolza.NativeRotationSectorFrame.covariant_gram,
      ``Bolza.NativeRotationSectorFrame.overlap_injective] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeRotationSectorFrame.scalar_commutant
#print axioms Bolza.NativeRotationSectorFrame.quad_of_scalar
#print axioms Bolza.NativeRotationSectorFrame.mem_of_proj_overlap
#print axioms Bolza.NativeRotationSectorFrame.generator_law
#print axioms Bolza.NativeRotationSectorFrame.quarter_law
#print axioms Bolza.NativeRotationSectorFrame.proj_covariant_of_finrank
#print axioms Bolza.NativeRotationSectorFrame.covariant_gram
#print axioms Bolza.NativeRotationSectorFrame.overlap_injective

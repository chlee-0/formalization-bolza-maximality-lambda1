/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormCharacterFrame
public import Bolza.T3NativeFrameSpan

/-! Weak eigenvector and character-frame identities, with the eigenspace dimension
supplied to the native span theorem. The energy decomposition separates
the projection onto the eigenframe from the orthogonal remainder. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeCharacterFrame
open Set Topology Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi

section Form
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- A surjective map preserving D and M keeps the weak eigen identity. -/
theorem action_eigen (R : V →ₗ[ℝ] V) (hRD : ∀ u v, D (R u) (R v) = D u v)
    (hRM : ∀ u v, M (R u) (R v) = M u v) (hR : Function.Surjective R) (Λ : ℝ) (e : V)
    (he : ∀ x, D e x = Λ * M e x) : ∀ x, D (R e) x = Λ * M (R e) x := by
  intro x
  obtain ⟨y, rfl⟩ := hR x
  rw [hRD, hRM, he]

/-- Energy of EVERY vector from its mass and its remainder off a weak eigenframe. -/
theorem energy_split (E : Fin 3 → V) (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x) (Λ : ℝ)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w) (x : V) :
    D x x = Λ * (M x x - M (FormTrialProjection.rem M E x) (FormTrialProjection.rem M E x)) +
      D (FormTrialProjection.rem M E x) (FormTrialProjection.rem M E x) := by
  have hx : x = FormTrialProjection.proj M E x + FormTrialProjection.rem M E x :=
    (FormTrialProjection.proj_add_rem M E x).symm
  have hDpr : D (FormTrialProjection.proj M E x) (FormTrialProjection.rem M E x) = 0 :=
    FormTrialProjection.form_proj_rem M E D
      (fun i w => FormTrialProjection.D_E_rem D M E hON hMs Λ heig i w) x x
  have hMpr : M (FormTrialProjection.proj M E x) (FormTrialProjection.rem M E x) = 0 :=
    FormTrialProjection.form_proj_rem M E M
      (fun i w => FormTrialProjection.M_E_rem M E hON hMs i w) x x
  have hDpp : D (FormTrialProjection.proj M E x) (FormTrialProjection.proj M E x) =
      Λ * M (FormTrialProjection.proj M E x) (FormTrialProjection.proj M E x) := by
    rw [FormTrialProjection.form_proj_left M E D, FormTrialProjection.form_proj_left M E M,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heig]; ring
  have hD : D x x = D (FormTrialProjection.proj M E x) (FormTrialProjection.proj M E x) +
      D (FormTrialProjection.rem M E x) (FormTrialProjection.rem M E x) := by
    conv_lhs => rw [hx]
    simp only [map_add, LinearMap.add_apply]
    rw [hDs (FormTrialProjection.rem M E x) (FormTrialProjection.proj M E x), hDpr]
    ring
  have hM : M x x = M (FormTrialProjection.proj M E x) (FormTrialProjection.proj M E x) +
      M (FormTrialProjection.rem M E x) (FormTrialProjection.rem M E x) := by
    conv_lhs => rw [hx]
    simp only [map_add, LinearMap.add_apply]
    rw [hMs (FormTrialProjection.rem M E x) (FormTrialProjection.proj M E x), hMpr]
    ring
  rw [hD, hM, hDpp]
  ring

/-- Satisfiability of `action_eigen` only (identity map, zero forms). -/
theorem example_action : ∀ x : ℝ,
    (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1) x =
      0 * (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1) x :=
  action_eigen (V := ℝ) 0 0 LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl)
    Function.surjective_id 0 1 (fun _ => by simp)

end Form

section Native
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "lam" => BolzaSpectralInput.lambdaB G A

/-- The weak eigen identity against EVERY full-H1 test gives membership in the entire
actual eigenspace. -/
theorem weak_mem_eigenspace :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ u : H0, (∀ v, D0n u v = lam * M0n u v) →
      sv u ∈ BolzaSpectralInput.eigenspace G A := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro u hu
  have hrep : ThinPartSourceOperator.Represents G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (sv u) (lam • sv u) := by
    refine ⟨u, rfl, fun v => ?_⟩
    rw [← LocalMaximalitySourceRayleigh.energy_apply, hu v, real_inner_smul_left]
    rfl
  obtain ⟨hd, hl⟩ := (ThinPartSourceOperator.operator_graph_iff G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A (sv u) (lam • sv u)).mpr hrep
  have hx : sv u ∈ ThinPartSourceOperator.eigenspace G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A lam :=
    (ThinPartSourceOperator.eigenspace_iff G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A lam (sv u)).mpr ⟨hd, hl⟩
  exact hx

/-- A D0n/M0n-preserving surjective map on the full H1 space keeps the span of an
orthonormal actual eigenframe. -/
theorem native_action_span_of_finrank
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ E : Fin 3 → H0, (∀ i, sv (E i) ∈ BolzaSpectralInput.eigenspace G A) →
      (∀ i v, D0n (E i) v = lam * M0n (E i) v) →
      (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) →
      ∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ i, R (E i) ∈ Submodule.span ℝ (Set.range E) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro E hE heig hON R hRD hRM hR i
  have hRe : ∀ j v, D0n (R (E j)) v = lam * M0n (R (E j)) v := fun j =>
    action_eigen D0n M0n R hRD hRM hR lam (E j) (heig j)
  have hRo : ∀ j k, M0n (R (E j)) (R (E k)) = if j = k then 1 else 0 := fun j k => by
    rw [hRM]; exact hON j k
  have hexp := T3NativeFrameChange.native_span_of_finrank G A hdim (fun j => R (E j)) E
    (fun j => weak_mem_eigenspace G A _ (hRe j)) hRo hE hON i
  rw [hexp]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Native

end Bolza.T3NativeCharacterFrame

run_cmd do
  for n in [``Bolza.T3NativeCharacterFrame.action_eigen,
      ``Bolza.T3NativeCharacterFrame.energy_split,
      ``Bolza.T3NativeCharacterFrame.example_action,
      ``Bolza.T3NativeCharacterFrame.weak_mem_eigenspace,
      ``Bolza.T3NativeCharacterFrame.native_action_span_of_finrank] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeCharacterFrame.action_eigen
#print axioms Bolza.T3NativeCharacterFrame.energy_split
#print axioms Bolza.T3NativeCharacterFrame.example_action
#print axioms Bolza.T3NativeCharacterFrame.weak_mem_eigenspace
#print axioms Bolza.T3NativeCharacterFrame.native_action_span_of_finrank

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.BolzaSpectralInputDefs
public import Bolza.T3NativeBaselineEigen

/-! Actual baseline-slot inputs on the SAME G, native volume and full H1.

* `first_eigen_identity`: every element of the actual first eigenspace has a full-H1
  lift whose baseline energy satisfies `D0 e v = lambdaB * M0 e v` against EVERY full-H1
  test `v`. This uses only the existing operator weak identity; no spectral axiom.
* `orthonormal_eigenframe_of_finrank`: a first eigenspace of dimension three gives three such
  lifts whose native mass Gram matrix is exactly `delta_ij`.
* `eigenframe_defect_zero`: on such a frame the baseline defect vanishes in every
  direction, so the regional baseline slot holds with `b0 = 0` at `Λ = lambdaB`.
* `actual_defect_bound`: `|(D0 - Λ M0)(x,y)| ≤ (1+|Λ|) ‖x‖ ‖y‖` in the actual H1 graph norm.
* `perturbed_budget`: a frame within `Cδ * t` of an eigenframe in the H1 graph norm has
  defect at most `3 * (1 + lambdaB) * Cδ^2 * t^2` on every unit direction.

The accepted `NativePrimitiveData` fixes `cone` to the T01 baseline trial
`T3AxialBaseline.cone G A m5`. That trial does not depend on the parameter, so its
distance to the eigenspace is a fixed number, not `O(t)`. These results do not bound
that trial. A caller must use an eigenframe (or a parameter-dependent frame with a proved
`O(t)` H1 distance) in a separately compiled physical caller. No family, WP, radius or
local-maximality conclusion follows.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeBaselineActual
open Set Topology Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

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

/-- Weak eigenidentity of the actual first eigenspace against every full-H1 test. -/
theorem first_eigen_identity :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ x ∈ BolzaSpectralInput.eigenspace G A,
      ∃ e : H0, sv e = x ∧ ∀ v : H0, D0n e v = lam * M0n e v := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro x hx
  have hx' : x ∈ ThinPartSourceOperator.eigenspace G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A lam := hx
  obtain ⟨hd,hl⟩ := (ThinPartSourceOperator.eigenspace_iff G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG A lam x).mp hx'
  have he : sv (ThinPartSourceOperator.h1Lift G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A ⟨x,hd⟩) = x :=
    ThinPartSourceOperator.h1Lift_value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A ⟨x,hd⟩
  refine ⟨ThinPartSourceOperator.h1Lift G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A ⟨x,hd⟩,he,?_⟩
  refine T3NativeBaselineEigen.eigen_of_weak D0n M0n sv (fun u w => rfl) lam _
    (ThinPartSourceOperator.laplace G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A ⟨x,hd⟩) (fun v => ?_) (by rw [he]; exact hl)
  rw [LocalMaximalitySourceRayleigh.energy_apply]
  exact ThinPartSourceOperator.laplace_weak G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A ⟨x,hd⟩ v

/-- A three-dimensional native first eigenspace has a native-mass orthonormal eigenframe. -/
theorem orthonormal_eigenframe_of_finrank
    (hr : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ E : Fin 3 → H0, (∀ i, sv (E i) ∈ BolzaSpectralInput.eigenspace G A) ∧
      (∀ i v, D0n (E i) v = lam * M0n (E i) v) ∧
      (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  haveI : FiniteDimensional ℝ (BolzaSpectralInput.eigenspace G A) :=
    Module.finite_of_finrank_pos (by rw [hr]; norm_num)
  let ob := (stdOrthonormalBasis ℝ (BolzaSpectralInput.eigenspace G A)).reindex (finCongr hr)
  have hid := first_eigen_identity G A
  have hlift : ∀ i : Fin 3, ∃ e : H0, sv e = ((ob i : BolzaSpectralInput.eigenspace G A) :
      Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) ∧ ∀ v : H0, D0n e v = lam * M0n e v :=
    fun i => hid _ (ob i).property
  choose E hE hEig using hlift
  refine ⟨E,fun i => by rw [hE i]; exact (ob i).property,hEig,?_⟩
  intro i j
  have hg : M0n (E i) (E j) = inner ℝ (sv (E i)) (sv (E j)) := rfl
  rw [hg,hE i,hE j,← Submodule.coe_inner]
  exact orthonormal_iff_ite.mp ob.orthonormal i j

/-- On an actual eigenframe the baseline defect vanishes in every direction. -/
theorem eigenframe_defect_zero :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ (E : Fin 3 → H0), (∀ i v, D0n (E i) v = lam * M0n (E i) v) →
      ∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
        (b : OrthonormalBasis (Fin 3) ℝ U) (u : U),
        (D0n - lam • M0n) (b.toBasis.constr ℝ E u) (b.toBasis.constr ℝ E u) = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro E hE U _ _ b u
  exact T3NativeBaselineEigen.eigen_frame_defect_zero D0n M0n lam b E hE u

/-- Full-H1 graph-norm bound for the actual baseline defect form. -/
theorem actual_defect_bound :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup
      G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
    ∀ (Λ : ℝ) (x y : H0), |(D0n - Λ • M0n) x y| ≤ (1+|Λ|)*(‖x‖*‖y‖) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
  intro Λ x y
  exact T3NativeBaselineEigen.split_defect_bound D0n M0n Λ
    (LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    (LocalMaximalitySourceRayleigh.mass_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    (LocalMaximalitySourceRayleigh.energy_nonneg G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    (fun z => by
      rw [LocalMaximalitySourceRayleigh.mass_diag G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A]
      positivity)
    (LocalMaximalitySourceMeanZero.graph_norm_energy G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A) x y

/-- An `O(t)` H1 graph-norm perturbation of an actual eigenframe gives the quadratic
baseline budget. The `t`-dependence must come from the caller's frame. -/
theorem perturbed_budget :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup
      G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
    ∀ (E cone : Fin 3 → H0), (∀ i v, D0n (E i) v = lam * M0n (E i) v) →
      ∀ (Cδ t : ℝ), (∀ i, ‖cone i - E i‖ ≤ Cδ*t) →
      ∀ {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
        (b : OrthonormalBasis (Fin 3) ℝ U) (u : U), ‖u‖=1 →
        (D0n - lam • M0n) (b.toBasis.constr ℝ cone u) (b.toBasis.constr ℝ cone u) ≤
          (3*(1+lam)*Cδ^2)*t^2 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
  intro E cone hE Cδ t hδ U _ _ b u hu
  have hpos : 0 < lam := by
    letI : CompactSpace Space := CurveAtlas.topology_model.1
    exact ThinPartSourceThin.firstValue_pos G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A
  have habs : |lam| = lam := abs_of_pos hpos
  have h := T3NativeBaselineEigen.split_budget_rate D0n M0n lam
    (LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    (LocalMaximalitySourceRayleigh.mass_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    (LocalMaximalitySourceRayleigh.energy_nonneg G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    (fun z => by
      rw [LocalMaximalitySourceRayleigh.mass_diag G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A]
      positivity)
    (LocalMaximalitySourceMeanZero.graph_norm_energy G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A)
    b cone E (fun i => cone i - E i) (fun i => (add_sub_cancel (E i) (cone i)).symm) hE
    Cδ t hδ u hu
  rwa [habs] at h
end Bolza.T3NativeBaselineActual

run_cmd do
  for n in [``Bolza.T3NativeBaselineActual.first_eigen_identity,
      ``Bolza.T3NativeBaselineActual.orthonormal_eigenframe_of_finrank,
      ``Bolza.T3NativeBaselineActual.eigenframe_defect_zero,
      ``Bolza.T3NativeBaselineActual.actual_defect_bound,
      ``Bolza.T3NativeBaselineActual.perturbed_budget] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
#check @Bolza.T3NativeBaselineActual.first_eigen_identity
#check @Bolza.T3NativeBaselineActual.orthonormal_eigenframe_of_finrank
#check @Bolza.T3NativeBaselineActual.eigenframe_defect_zero
#check @Bolza.T3NativeBaselineActual.actual_defect_bound
#check @Bolza.T3NativeBaselineActual.perturbed_budget

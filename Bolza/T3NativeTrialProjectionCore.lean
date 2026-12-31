/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.BolzaSpectralInputDefs
public import Bolza.FormTrialProjection

/-! Native projection for an orthonormal frame on the original full H¹ space.
Orthogonality to the whole first eigenspace takes its dimension as a premise.
The projected Gram bound uses the native forms and the supplied remainder bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeTrialProjection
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
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- Orthogonality to an orthonormal frame of the three-dimensional first eigenspace implies orthogonality to that eigenspace. -/
theorem frame_orth_of_finrank
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ E : Fin 3 → H0, (∀ i, sv (E i) ∈ BolzaSpectralInput.eigenspace G A) →
      (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) →
      ∀ r : H0, (∀ i, M0n (E i) r = 0) → sv r ∈ (BolzaSpectralInput.eigenspace G A)ᗮ := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro E hE hON r hr
  let f : Fin 3 → BolzaSpectralInput.eigenspace G A := fun i => ⟨sv (E i), hE i⟩
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    exact hON i j
  let b := basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
    (by rw [hdim]; simp)
  rw [Submodule.mem_orthogonal]
  intro x hx
  let y : BolzaSpectralInput.eigenspace G A := ⟨x, hx⟩
  have hy : x = ((∑ i, b.repr y i • b i : BolzaSpectralInput.eigenspace G A) :
      Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) := by
    rw [b.sum_repr y]
  rw [hy, Submodule.coe_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [Submodule.coe_smul, real_inner_smul_left]
  have hbi : ((b i : BolzaSpectralInput.eigenspace G A) :
      Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) = sv (E i) := by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, f]
  rw [hbi]
  have hm : M0n (E i) r = inner ℝ (sv (E i)) (sv r) := rfl
  rw [← hm, hr i, mul_zero]

/-- Gram lower bound for the projected native trial frame. -/
theorem native_projected_gram :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ E : Fin 3 → H0, (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) →
      ∀ (trial : Fin 3 → H0), (∀ i j, M0n (trial i) (trial j) = if i = j then 1 else 0) →
      ∀ e2 : ℝ, ∑ i, M0n (FormTrialProjection.rem M0n E (trial i))
          (FormTrialProjection.rem M0n E (trial i)) ≤ e2 →
      ∀ c : Fin 3 → ℝ, (1 - e2) * ∑ i, c i ^ 2 ≤
        M0n (FormTrialProjection.proj M0n E (∑ i, c i • trial i))
          (FormTrialProjection.proj M0n E (∑ i, c i • trial i)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro E hON trial htON e2 hsum c
  exact FormTrialProjection.projected_gram M0n E hON
    (LocalMaximalitySourceRayleigh.mass_symmetric _ _ _ _ _ _ _ _)
    (fun x => by rw [LocalMaximalitySourceRayleigh.mass_diag]; positivity)
    trial htON e2 hsum c

end Bolza.T3NativeTrialProjection

run_cmd do
  for n in [``Bolza.T3NativeTrialProjection.frame_orth_of_finrank,
      ``Bolza.T3NativeTrialProjection.native_projected_gram] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeTrialProjection.frame_orth_of_finrank
#print axioms Bolza.T3NativeTrialProjection.native_projected_gram

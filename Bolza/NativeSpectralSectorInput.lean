/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeSpectralSectorInputDefs
public import Bolza.T3NativeTrialProjectionCore
public import Bolza.FormSectorTrialProjection

/-! Full-H¹ gap from explicit native spectral inputs and sector projection.
The historical wrappers are in `Bolza.NativeSpectralSectorInputCompat`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.NativeSpectralSectorInput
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
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "lam" => BolzaSpectralInput.lambdaB G A

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full-H1 gap at `c` from bounds on the first value, at least three first
eigenmodes, and the supplied fourth-value input. -/
theorem global_gap_of_first_bounds (hpos : 0 < lam) (hupper : lam ≤ BolzaSpectralInput.upper)
    (hdim : 3 ≤ Module.finrank ℝ (BolzaSpectralInput.eigenspace G A))
    {c : ℝ} (hc : BolzaSpectralInput.upper < c) (hI : GlobalInput G A c) :
    letI := gR
    ∀ u : H0, (∫ p, sv u p ∂BolzaSpectralInput.nativeVolume G) = 0 →
      sv u ∈ (BolzaSpectralInput.eigenspace G A)ᗮ →
      c * ‖sv u‖ ^ 2 ≤
        ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
          G.projection_eq G.localDiffeo HG A u u := by
  letI := gR
  have hd : 3 ≤ Module.finrank ℝ (ThinPartSourceOperator.eigenspace
      G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
      (BolzaSpectralInput.lambdaB G A)) := by
    change 3 ≤ Module.finrank ℝ (BolzaSpectralInput.eigenspace G A)
    exact hdim
  have hlt : BolzaSpectralInput.lambdaB G A < c :=
    hupper.trans_lt hc
  have hfour : c ≤ ThinPartFormMinMax.formFourthValue G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A := by
    change c ≤ BolzaSpectralInput.fourthValue G A
    exact hI.fourth.le
  have h := ThinPartFormMinMax.source_first_triplet_full G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A
    (BolzaSpectralInput.lambdaB G A) c hpos hlt hd hfour
  exact h.2.2

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global gap in form language for an orthonormal actual eigenframe, from
bounds on the first value, dimension three, and the supplied fourth-value input. -/
theorem native_global_gap_of_first_bounds
    (hpos : 0 < lam) (hupper : lam ≤ BolzaSpectralInput.upper)
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3)
    {c : ℝ} (hc : BolzaSpectralInput.upper < c) (hI : GlobalInput G A c) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ E : Fin 3 → H0, (∀ i, sv (E i) ∈ BolzaSpectralInput.eigenspace G A) →
      (∀ i j, M0n (E i) (E j) = if i = j then 1 else 0) →
      ∀ r : H0, M0n one0 r = 0 → (∀ i, M0n (E i) r = 0) →
        c * M0n r r ≤ D0n r r := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro E hE hON r hmean hr
  rw [LocalMaximalitySourceRayleigh.mass_one] at hmean
  have horth := T3NativeTrialProjection.frame_orth_of_finrank G A hdim E hE hON r hr
  have h := global_gap_of_first_bounds G A hpos hupper hdim.ge hc hI r hmean horth
  rw [LocalMaximalitySourceRayleigh.mass_diag, LocalMaximalitySourceRayleigh.energy_apply]
  exact h

section Sector

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L : Type*} [TopologicalSpace L]
  {D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {one : V} {vmap : V → L} {Λ b : ℝ} {ι : Type}
  {R : ι → V →ₗ[ℝ] V} {E trial : Fin 3 → V}

/-- The frame projection of any vector lies in the sector. -/
theorem SectorInput.proj_mem (I : SectorInput D M one vmap Λ b R E trial) (v : V) :
    FormTrialProjection.proj M E v ∈ I.S :=
  FormSectorTrialProjection.proj_mem M E I.S I.frame_mem v

/-- The frame remainder of a sector vector lies in the sector. -/
theorem SectorInput.rem_mem (I : SectorInput D M one vmap Λ b R E trial) (v : V)
    (hv : v ∈ I.S) : FormTrialProjection.rem M E v ∈ I.S :=
  FormSectorTrialProjection.rem_mem M E I.S I.frame_mem v hv

end Sector

end Bolza.NativeSpectralSectorInput

#print axioms Bolza.NativeSpectralSectorInput.global_gap_of_first_bounds
#print axioms Bolza.NativeSpectralSectorInput.native_global_gap_of_first_bounds
#print axioms Bolza.NativeSpectralSectorInput.SectorInput.proj_mem
#print axioms Bolza.NativeSpectralSectorInput.SectorInput.rem_mem

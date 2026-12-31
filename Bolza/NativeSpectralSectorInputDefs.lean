/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.BolzaSpectralInputDefs

/-! Native spectral input structures on the original metric and full H¹ domain.

`GlobalInput` compares a cutoff to the fourth multiplicity-counted mean-zero min-max value.
`SectorInput` gives a gap on a subspace containing the frame and trials, with orthogonality
to the constant and frame tested in the native mass form. The manuscript's cutoffs are
`globalCutoff = 39/10` and `sectorCutoff = 10`. -/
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
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "val" => LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "lam" => BolzaSpectralInput.lambdaB G A

/-- The global cutoff of the current source: `λ₄ > 3.9`. -/
def globalCutoff : ℝ := 39 / 10

/-- The sector cutoff of the current source on `H_ρ ∩ E^⊥`. -/
def sectorCutoff : ℝ := 10

theorem upper_lt_global : BolzaSpectralInput.upper < globalCutoff := by
  norm_num [BolzaSpectralInput.upper, globalCutoff]

theorem global_lt_sector : globalCutoff < sectorCutoff := by
  norm_num [globalCutoff, sectorCutoff]

theorem global_lt_cutoff : globalCutoff < BolzaSpectralInput.cutoff := by
  norm_num [globalCutoff, BolzaSpectralInput.cutoff]

/-- Global spectral input: `c` lies below the fourth multiplicity-counted mean-zero
min-max value of the full original H1 domain. A hypothesis, not an axiom. -/
structure GlobalInput (c : ℝ) : Prop where
  fourth : c < BolzaSpectralInput.fourthValue G A

section Sector

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L : Type*} [TopologicalSpace L]

/-- Sector spectral input with cutoff `b`, stated for any forms `D`, `M`, constant `one`,
L² value map `vmap` and eigenvalue `Λ` on a real vector space `V`. The native input is
`SectorInput D0n M0n one0 ⇑val lam b R E trial` with the metric `gR` opened by statement-level
`letI` (see `native_sector_gap_mono`); the bundle is not abstracted. The frame `E` and the
trials are given. `vmap`, `Λ` and `R` are signature parameters only: no field mentions
them. -/
structure SectorInput (D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (one : V) (vmap : V → L) (Λ b : ℝ)
    {ι : Type} (R : ι → V →ₗ[ℝ] V) (E trial : Fin 3 → V) where
  /-- The sector, as a subspace of the full H1 space. -/
  S : Submodule ℝ V
  /-- The frame lies in the sector. -/
  frame_mem : ∀ i, E i ∈ S
  /-- The trials lie in the sector. -/
  trial_mem : ∀ i, trial i ∈ S
  /-- The sector gap on `S ∩ (1 ⊕ E)^⊥`. -/
  gap : ∀ r ∈ S, M one r = 0 → (∀ i, M (E i) r = 0) → b * M r r ≤ D r r

variable {D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {one : V} {vmap : V → L} {Λ b : ℝ} {ι : Type}
  {R : ι → V →ₗ[ℝ] V} {E trial : Fin 3 → V}

/-- A sector gap at `b` gives the sector gap at every smaller cutoff, for a nonnegative mass. -/
theorem SectorInput.gap_mono (I : SectorInput D M one vmap Λ b R E trial) {b' : ℝ}
    (hb : b' ≤ b) (hM : ∀ x, 0 ≤ M x x) :
    ∀ r ∈ I.S, M one r = 0 → (∀ i, M (E i) r = 0) → b' * M r r ≤ D r r := by
  intro r hr hone hE
  have h := I.gap r hr hone hE
  have h2 := mul_le_mul_of_nonneg_right hb (hM r)
  linarith

end Sector

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native sector gap at every smaller cutoff. The native mass is nonnegative
(`mass_diag`). -/
theorem native_sector_gap_mono :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ (b b' : ℝ) {ι : Type} (R : ι → H0 →ₗ[ℝ] H0) (E trial : Fin 3 → H0)
      (I : SectorInput D0n M0n one0 ⇑val lam b R E trial), b' ≤ b →
      ∀ r ∈ I.S, M0n one0 r = 0 → (∀ i, M0n (E i) r = 0) → b' * M0n r r ≤ D0n r r := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro b b' ι R E trial I hb
  exact I.gap_mono hb (fun x => by rw [LocalMaximalitySourceRayleigh.mass_diag]; positivity)

end Bolza.NativeSpectralSectorInput

#print axioms Bolza.NativeSpectralSectorInput.GlobalInput
#print axioms Bolza.NativeSpectralSectorInput.SectorInput
#print axioms Bolza.NativeSpectralSectorInput.upper_lt_global
#print axioms Bolza.NativeSpectralSectorInput.global_lt_sector
#print axioms Bolza.NativeSpectralSectorInput.global_lt_cutoff
#print axioms Bolza.NativeSpectralSectorInput.SectorInput.gap_mono
#print axioms Bolza.NativeSpectralSectorInput.native_sector_gap_mono

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeChamberEnergy
public import Bolza.LocalMaximalitySourceSelectedGradient

/-! The Temple ratio premise of the actual trial triple reduces to ONE chamber inequality.

Generic (context of `LocalMaximalitySourceReferenceEnergy.reference_formula`):
* `density_ae`: for a smooth family `T` with assembled frame data and an H1 element u with
  `u =ᵐ T z`, the selected H1 gradient density is pointwise a.e. the literal coefficient density:
  `⟪sg u, sg u⟫ =ᵐ 4‖coefficient z‖²` (from `LocalMaximalitySourceSelectedGradient.smooth_gradient_ae`,
  `LocalMaximalityModelSourceTrial.gradient_eq`, `SmoothEnergy.energyDensity_eq`).

Actual curve (SAME G, native volume `μN = νN`, full actual H1, D0n, M0n):
* `trial_density_ae`: this identity for the literal trial components.
* `trial_energy_le_48_coefficient` (no wall premise):
  `∑ₙ D0n (T n) (T n) ≤ 48 · ∫_{crd⁻¹ closedChamber} ∑ₙ 4‖coefficientₙ‖² dνN`.
* `chamber_ratio`: for EVERY `Ub ≥ 0`, the closed/open ONE-chamber inequality
  `∫_{closed chamber} ∑ₙ 4‖coefficientₙ‖² dνN ≤ Ub · ∫_{open chamber} ∑ₙ componentₙ² dνN`
  gives `∑ₙ D0n (T n) (T n) ≤ Ub · ∑ₙ M0n (T n) (T n)`.

The theorem `chamber_ratio` assumes the one-chamber inequality. It converts
the chamber integral bound into an inequality for the total trial energy
and mass without dividing by the total mass. The separate energy
estimate `trial_energy_le_48_coefficient` is used in
`NativeSphereChamberEnergy.coordinate_dirichlet_sum_le`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeChamberRatio
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveDensityTransport

section Generic
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=
    FrameChange.assembledMetric cover rho p v w)
  (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → Space)
  (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    ∀ (z : ℍ) (v w : TangentSpace C z),
      inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
  (A : ThinPartAmbientL2.Cover Γ h)
include hr hbase

/-- The selected H1 gradient density of a smooth admitted element is pointwise a.e. the literal
coefficient density `4‖coefficient‖²`. -/
theorem density_ae {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (T : Z →ₗ[ℝ] (Space → ℝ)) (hT : ∀ z,ContMDiff C IR ω (T z)) (z : Z) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (sourceCover_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ u : ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A,
      (∀ᵐ p ∂ThinPartSourceVolume.metricVolume Γ h e,u.val p=T z p) →
      (fun p => @inner ℝ (TangentSpace P p) _
          (ThinPartSourceH1.gradient Γ h pr e ep sm hg A u p)
          (ThinPartSourceH1.gradient Γ h pr e ep sm hg A u p)) =ᵐ[ThinPartSourceVolume.metricVolume Γ h e]
        fun p => 4*‖SmoothFrame.coefficient T hT cover rho z p‖^2 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (sourceCover_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro u hu
  have hInf : ContMDiff C IR ∞ (T z) := (hT z).of_le (by simp)
  have hWeak := LocalMaximalitySourceSelectedGradient.smooth_gradient_ae Γ h pr e ep sm hg A
    (T z) (ThinPartRealModel.scalar_smooth (T z) hInf) u hu
  let X0 := fun p => SmoothEnergy.gradient T cover rho z p
  have hpos := LocalMaximalityCurveCoefficient.rho_pos cover rho hr hbase
  have hX : ∀ p v,g0.g.inner p (X0 p) v=mfderiv C IR (T z) p v := by
    intro p v
    rw [hbase]
    exact SmoothEnergy.gradient_pairing T cover rho hr hpos z p v
  have hReal := LocalMaximalityModelSourceTrial.gradient_eq (gC := g0)
    Γ h pr e ep sm hg (T z) hInf X0 hX
  filter_upwards [hWeak] with p hp
  rw [hp, hReal]
  exact (LocalMaximalityModelMetric.gradient_energy (gC := g0) p (X0 p) (X0 p)).trans (by
    rw [hbase]
    exact SmoothEnergy.energyDensity_eq T hT cover rho hr hpos z p)

end Generic

section Native
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "crd" => SphereGeneratorAction.coordinates
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "νN" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sg" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
/-- The actual selected gradient density of an admitted trial component is a.e. the literal
coefficient density of that component. -/
theorem trial_density_ae {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ)
    (c d : ι → Fin 2) (n : Fin 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ u : H0, (∀ᵐ p ∂μN, (sv u : Space → ℝ) p = T3NativeTrialLaws.component s coef a b c d n p) →
      (fun p => @inner ℝ (TangentSpace P p) _ (sg u p) (sg u p)) =ᵐ[μN]
        fun p => 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
          (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
          (EquivariantEnergy.column n) p‖ ^ 2 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro u hu
  have hcol : ∀ p, EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column n) p =
      T3NativeTrialLaws.component s coef a b c d n p := fun p =>
    EquivariantEnergy.column_value s coef a b c d n p
  have hu' : ∀ᵐ p ∂μN, u.val p =
      EquivariantEnergy.values s coef a b c d (EquivariantEnergy.column n) p := by
    filter_upwards [hu] with p hp
    rw [hcol]
    exact hp
  exact density_ae (g0 := G.metric) MeasurableFrame.canonicalCover G.rho G.compatible
    G.assembled G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG A
    (EquivariantEnergy.values s coef a b c d) (EquivariantEnergy.smooth_values s coef a b c d)
    (EquivariantEnergy.column n) u hu'

/-- Wall-free closed-chamber upper bound for the actual summed trial energy, in the literal
coefficient density over the native real atlas volume. -/
theorem trial_energy_le_48_coefficient {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ T : Fin 3 → H0,
      (∀ n, ∀ᵐ p ∂μN, (sv (T n) : Space → ℝ) p = T3NativeTrialLaws.component s coef a b c d n p) →
      ∑ n : Fin 3, D0n (T n) (T n) ≤
        48 * ∫ p in crd ⁻¹' NativeChamberEnergy.closedChamber,
          ∑ n : Fin 3, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
            (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
            (EquivariantEnergy.column n) p‖ ^ 2 ∂νN := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro T hT
  have hle := NativeChamberEnergy.trial_energy_le_48 G A s coef a b c d T hT
  have hall : ∀ᵐ p ∂μN, ∀ n : Fin 3,
      @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p) =
        4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
          (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
          (EquivariantEnergy.column n) p‖ ^ 2 := by
    rw [ae_all_iff]
    intro n
    exact trial_density_ae G A s coef a b c d n (T n) (hT n)
  have heq : ∫ p in crd ⁻¹' NativeChamberEnergy.closedChamber,
        ∑ n : Fin 3, @inner ℝ (TangentSpace P p) _ (sg (T n) p) (sg (T n) p) ∂μN =
      ∫ p in crd ⁻¹' NativeChamberEnergy.closedChamber,
        ∑ n : Fin 3, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
          (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
          (EquivariantEnergy.column n) p‖ ^ 2 ∂μN := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hall] with p hp
    exact Finset.sum_congr rfl (fun n _ => hp n)
  have hv : νN = μN := T3NativeWPMeasure.native_volume G
  rw [hv, ← heq]
  exact hle

/-- The Temple ratio premise of the actual trial triple follows from ONE closed/open chamber
inequality between the literal energy and mass densities. -/
theorem chamber_ratio {ι : Type*} (s : Finset ι) (coef : ι → ℝ) (a b : ι → ℕ)
    (c d : ι → Fin 2) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∀ T : Fin 3 → H0,
      (∀ n, ∀ᵐ p ∂μN, (sv (T n) : Space → ℝ) p = T3NativeTrialLaws.component s coef a b c d n p) →
      ∀ Ub : ℝ, 0 ≤ Ub →
      (∫ p in crd ⁻¹' NativeChamberEnergy.closedChamber,
          ∑ n : Fin 3, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
            (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
            (EquivariantEnergy.column n) p‖ ^ 2 ∂νN) ≤
        Ub * ∫ p in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN →
      ∑ n : Fin 3, D0n (T n) (T n) ≤ Ub * ∑ n : Fin 3, M0n (T n) (T n) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  intro T hT Ub hU hrec
  have hE := trial_energy_le_48_coefficient G A s coef a b c d T hT
  have hM := NativeChamberMass.trial_mass_ge_48 G A s coef a b c d T hT
  calc ∑ n : Fin 3, D0n (T n) (T n)
      ≤ 48 * ∫ p in crd ⁻¹' NativeChamberEnergy.closedChamber,
          ∑ n : Fin 3, 4 * ‖SmoothFrame.coefficient (EquivariantEnergy.values s coef a b c d)
            (EquivariantEnergy.smooth_values s coef a b c d) MeasurableFrame.canonicalCover G.rho
            (EquivariantEnergy.column n) p‖ ^ 2 ∂νN := hE
    _ ≤ 48 * (Ub * ∫ p in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN) :=
        mul_le_mul_of_nonneg_left hrec (by norm_num)
    _ = Ub * (48 * ∫ p in ThinPartCoordinateChambers.sourceChamber crd,
          ∑ n : Fin 3, T3NativeTrialLaws.component s coef a b c d n p ^ 2 ∂νN) := by ring
    _ ≤ Ub * ∑ n : Fin 3, M0n (T n) (T n) := mul_le_mul_of_nonneg_left hM hU

end Native

end Bolza.NativeChamberRatio

run_cmd do
  for n in [
    ``Bolza.NativeChamberRatio.density_ae,
    ``Bolza.NativeChamberRatio.trial_density_ae,
    ``Bolza.NativeChamberRatio.trial_energy_le_48_coefficient,
    ``Bolza.NativeChamberRatio.chamber_ratio] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeChamberRatio.density_ae
#print axioms Bolza.NativeChamberRatio.trial_density_ae
#print axioms Bolza.NativeChamberRatio.trial_energy_le_48_coefficient
#print axioms Bolza.NativeChamberRatio.chamber_ratio

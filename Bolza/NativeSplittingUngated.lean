/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeCharacterPremise
public import Bolza.FormCharacterFrame
public import Bolza.NativeFamilyDirection
public import Bolza.TraceProjectionInputs

/-! Remove the cone gate from the entrywise splitting on the same native frame.

The gated theorem returns the witness norm. Its entrywise proof uses the
exact signed coefficients in the decomposition. Apply that proof to the
same normalized projection after passing the trial laws to the frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Bolza.NativeSplittingUngated

open Complex Topology MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal
open GluedCurve CurveAtlas GeneratorTransport

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "C" => MeasurableFrame.canonicalCover
local notation "NU" => GeneratorTransport.sourceSelected C G.rho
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
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw C G.rho
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "w" => T3NativeWPUnits.weight G

/-- The entrywise first variation on the normalized projected trial frame for
every signed decomposition. The basis-span premise is the output of
`T3NativeCharacterFrame.native_action_span` in the native frame construction. -/
theorem splitting_ungated :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (D : H0 →ₗ[ℝ] (Space → ℂ)) (_hDraw : ∀ u, D u =ᵐ[mu0] RAW (GRAD u))
      (hd : ∀ u, MemLp (D u) 2 mu0) (basis trial : Fin 3 → H0),
    ∀ (_hON : ∀ i j, M0n (basis i) (basis j) = if i = j then 1 else 0)
      (_hSpan : ∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ i, R (basis i) ∈ Submodule.span ℝ (Set.range basis))
      (_hX : ∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.reciprocal.homeomorph p)) =ᵐ[mu0]
        fun p => Octahedral.turnX i i * (sv (trial i) : Space → ℝ) p)
      (_hZ : ∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.negation.homeomorph p)) =ᵐ[mu0]
        fun p => Octahedral.turnZ i i * (sv (trial i) : Space → ℝ) p)
      (_hC : ∀ i, (fun p => (sv (trial i) : Space → ℝ) (Generator.cycle.homeomorph p)) =ᵐ[mu0]
        fun p => (sv (trial (T3NativeCharacterIdentity.cyc i)) : Space → ℝ) p)
      (_hComponents : ∀ i, ∃ (J : Type) (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
        (c d : J → Fin 2) (n : Fin 3) (κ : ℝ), ((sv (trial i) : Lp ℝ 2 mu0) : Space → ℝ) =ᵐ[mu0]
          fun p => κ * T3NativeTrialLaws.component s coef a b c d n p),
    let F := TraceProjectionInputs.alignedFrame M0n basis trial
    ∀ (mu : Space → ℂ) (k : ℝ) (hmu : AEStronglyMeasurable mu mu0)
      (hb : ∀ᵐ p ∂mu0, ‖mu p‖ ≤ k) (x ys : Fin 3 → ℝ),
    mu = (∑ m, x m • NU m) + (∑ m, ys m • (I • NU m)) →
    ∀ j l, GradientForm.l2Form mu0 D hd mu k hmu hb (F j) (F l) =
      Octahedral.splitting (FormPullback.variation mu0 (I • NU 0) (D (F 0)) (D (F 2))) ys j l := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro D hDraw hd basis trial hON hSpan hX hZ hC hComponents
  let F := TraceProjectionInputs.alignedFrame M0n basis trial
  have hInherit (R : H0 →ₗ[ℝ] H0) (hRD : ∀ u v, D0n (R u) (R v) = D0n u v)
      (hRM : ∀ u v, M0n (R u) (R v) = M0n u v) (hRs : Function.Surjective R)
      (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3) (hTrial : ∀ i, R (trial i) = c i • trial (σ i))
      (i : Fin 3) : R (F i) = c i • F (σ i) := by
    simp only [F, TraceProjectionInputs.alignedFrame, map_smul,
      FormCharacterFrame.proj_law M0n basis hON R hRM (hSpan R hRD hRM hRs) trial c σ hTrial]
    exact smul_comm _ _ _
  exact NativeCharacterPremise.native_character_identity G A D hDraw hd trial F hX hZ hC
    hComponents hInherit

/-- Explicit signed coordinates of a native family member. -/
theorem nativeMu_decomposition (x y : Fin 3 → ℝ) :
    T3NativeFullEnergy.nativeMu G x y =
      (∑ m, (((Real.sqrt w)⁻¹ • T3Corrector.DT x) m) • NU m) +
      (∑ m, (((Real.sqrt w)⁻¹ • T3Corrector.DT y) m) • (I • NU m)) := by
  calc
    _ = (Real.sqrt w)⁻¹ • NativeDirectionSphere.sphereDir NU (fun m => I • NU m)
        (T3Corrector.DT x) (T3Corrector.DT y) := NativeFamilyDirection.nativeMu_sphere G x y
    _ = _ :=
      (NativeFamilyDirection.sphereDir_smul NU (fun m => I • NU m) (Real.sqrt w)⁻¹
        (T3Corrector.DT x) (T3Corrector.DT y)).symm

/-- The imaginary coordinates of a member at native scale `t` are `t • ys'`. -/
theorem scaled_member_decomposition (x' ys' : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    T3NativeFullEnergy.nativeMu G ((t * Real.sqrt w) • T3Corrector.DT x')
        ((t * Real.sqrt w) • T3Corrector.DT ys') =
      (∑ m, ((t • x') m) • NU m) + (∑ m, ((t • ys') m) • (I • NU m)) := by
  calc
    _ = t • NativeDirectionSphere.sphereDir NU (fun m => I • NU m) x' ys' :=
      (NativeFamilyDirection.family_of_direction G x' ys' t ht).1
    _ = _ := (NativeFamilyDirection.sphereDir_smul NU (fun m => I • NU m) t x' ys').symm

run_cmd do
  for n in [``splitting_ungated, ``nativeMu_decomposition, ``scaled_member_decomposition] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

end Bolza.NativeSplittingUngated

#print axioms Bolza.NativeSplittingUngated.splitting_ungated
#print axioms Bolza.NativeSplittingUngated.nativeMu_decomposition
#print axioms Bolza.NativeSplittingUngated.scaled_member_decomposition

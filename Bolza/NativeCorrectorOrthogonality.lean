/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.AntipodalFrame
public import Bolza.T3Corrector
public import Bolza.TraceAssembledNative
public import Bolza.FormCharacterFrame

/-! The base-mass pairing of the aligned frame with the frozen correctors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace Bolza.NativeCorrectorOrthogonality

open MeasureTheory Filter Bundle
open scoped Manifold ContDiff ENNReal BigOperators
open GluedCurve CurveAtlas T3MultipletBaseline

/-- A linear combination of fixed frozen coefficients remains fixed. -/
theorem uL_fixed {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V) (χ : Fin 3 → Fin 3 → V) (i : Fin 3)
    (hχ : ∀ v, R (χ v i) = χ v i) (q : TraceQuadSlot.K) :
    R (TraceQuadSlot.uL χ i q) = TraceQuadSlot.uL χ i q := by
  change R (-(∑ v, q.1 v • χ v i)) = -(∑ v, q.1 v • χ v i)
  simp only [map_neg, map_sum, map_smul, hχ]

/-- Both literal multiplets in the frozen coefficients are even under the
antipodal action on the marked sphere. -/
theorem chiS_antipodal (v i : Fin 3) (p : Space) :
    T3Corrector.chiS v i (Antipodal.antipodal p) = T3Corrector.chiS v i p := by
  have hc (j : Fin 3) :
      SphereGeneratorAction.coordinates (Antipodal.antipodal p) j =
        -SphereGeneratorAction.coordinates p j := by
    unfold SphereGeneratorAction.coordinates
    rw [Antipodal.sphere_action]
    fin_cases j <;> simp
  have hp (j : Fin 3) (n : ℕ) :
      SphereGeneratorAction.coordinates (Antipodal.antipodal p) j ^ (2 * n) =
        SphereGeneratorAction.coordinates p j ^ (2 * n) := by
    simp only [pow_mul, hc, neg_pow_two]
  have hb (j : Fin 3) : EquivariantRegularity.branchFactor j (Antipodal.antipodal p) =
      EquivariantRegularity.branchFactor j p := by
    simp only [EquivariantRegularity.branchFactor, hc, neg_pow_two]
  have h₄ : sigma4 (Antipodal.antipodal p) = sigma4 p := by
    have hn : (4 : ℕ) = 2 * 2 := rfl
    simp only [sigma4, hn, hp]
  have hd (j : Fin 2) : doubletRaw (Antipodal.antipodal p) j = doubletRaw p j := by
    simp only [doubletRaw, doubletGenerator, envelope, invariantRow, beta, sigma6,
      h₄, hb, hc, pow_mul, neg_pow_two]
  have ht (r s u : Fin 3) : tripletAxial r s u (Antipodal.antipodal p) =
      tripletAxial r s u p := by
    simp only [tripletAxial, tripletRow, hp, hb]
    simp only [hc, neg_mul_neg]
  simp only [T3Corrector.chiS, hd, T3MultipletBaseline.tripletRaw, ht]

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)

/-- The pointwise parity of the source formula passes to the native L² class. -/
theorem corrector_value_even (K : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    MeasurePreserving Antipodal.antipodal mu0 mu0 →
    (fun p => (sv (T3Corrector.corrector G A K x i) : Space → ℝ) (Antipodal.antipodal p))
      =ᵐ[mu0] (sv (T3Corrector.corrector G A K x i) : Space → ℝ) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  intro hA
  have h := T3Corrector.corrector_ae G A K x i
  have hp := hA.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hp, h] with p hp h
  change (sv (T3Corrector.corrector G A K x i) : Space → ℝ) (Antipodal.antipodal p) =
    T3Corrector.correctorValue K x i (Antipodal.antipodal p) at hp
  rw [hp, h]
  simp only [T3Corrector.correctorValue, chiS_antipodal]

open TraceAssembledNative

/-- Antipodal parity gives the mass orthogonality on the actual aligned frame.
The corrector premise is stated on the native pullback values. -/
theorem horth {Ev Ef Dir : Type*}
    [AddCommGroup Ev] [Module ℝ Ev] [AddCommGroup Ef] [Module ℝ Ef]
    [AddCommGroup Dir] [Module ℝ Dir] :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (D : RawData H0 Ev Ef Dir Space), D.M = M0n →
      (∀ i j, M0n (D.basis i) (D.basis j) = if i = j then 1 else 0) →
      (∀ R : H0 →ₗ[ℝ] H0, (∀ u v, D0n (R u) (R v) = D0n u v) →
        (∀ u v, M0n (R u) (R v) = M0n u v) → Function.Surjective R →
        ∀ i, R (D.basis i) ∈ Submodule.span ℝ (Set.range D.basis)) →
      (∀ i, (fun p => (sv (D.trial i) : Space → ℝ) (Antipodal.antipodal p)) =ᵐ[mu0]
        fun p => -(sv (D.trial i) : Space → ℝ) p) →
      (∀ i, (fun p => (sv (D.u i) : Space → ℝ) (Antipodal.antipodal p)) =ᵐ[mu0]
        (sv (D.u i) : Space → ℝ)) →
      ∀ i, D.M (D.F i) (D.u i) = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro D hM hON hSpan hTrial hEven
  obtain ⟨R, _, hVal, _, hMass, _, _, _, _, _, _, _, hOdd, _, hFrame⟩ :=
    AntipodalFrame.antipodal_frame G A
  have hInherit (S : H0 →ₗ[ℝ] H0) (hSD : ∀ u v, D0n (S u) (S v) = D0n u v)
      (hSM : ∀ u v, M0n (S u) (S v) = M0n u v) (hSs : Function.Surjective S)
      (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3) (hLaw : ∀ i, S (D.trial i) = c i • D.trial (σ i))
      (i : Fin 3) : S (D.F i) = c i • D.F (σ i) := by
    simp only [RawData.F, hM, TraceProjectionInputs.alignedFrame, map_smul,
      FormCharacterFrame.proj_law M0n D.basis hON S hSM (hSpan S hSD hSM hSs)
        D.trial c σ hLaw]
    exact smul_comm _ _ _
  have hF := (hFrame D.trial D.F (fun i => hOdd _ (hTrial i)) hInherit).1
  intro i
  have hu : R (D.u i) = D.u i := by
    have h := T3NativeGeneratorAction.eq_smul_of_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (R (D.u i)) (D.u i) 1
      ((hVal (D.u i)).trans ((hEven i).trans (Filter.Eventually.of_forall fun p => by simp)))
    simpa only [one_smul] using h
  have heq := hMass (D.F i) (D.u i)
  rw [hF i, hu, map_neg, LinearMap.neg_apply] at heq
  rw [hM]
  linarith

end Bolza.NativeCorrectorOrthogonality

#print axioms Bolza.NativeCorrectorOrthogonality.uL_fixed
#print axioms Bolza.NativeCorrectorOrthogonality.chiS_antipodal
#print axioms Bolza.NativeCorrectorOrthogonality.corrector_value_even
#print axioms Bolza.NativeCorrectorOrthogonality.horth

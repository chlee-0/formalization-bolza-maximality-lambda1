/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060SpectralMultiplicityProof.FirstValue
import Bolza.KYBall.NativeMarkedTrialUpper
import Bolza.SpectralTrace.FirstTripleNative
import Bolza.SpectralTrace.NativeOctahedralRows

/-! Supply the marked first-triple argument with the native weak form,
the actual ordered basis, and a column of the signed wedge trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.FirstTripleMarked

open Bundle GluedCurve MeasureTheory
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open Ac0060SpectralMultiplicityProof
open EigenRegularityNative (eigenspaceAt)
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance compactCurve : CompactSpace Space := CurveAtlas.topology_model.1

section NativeForm
variable (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

/-- The sixth counted slot of the native resolvent spectrum. -/
def SixthSlot : Prop :=
  ∀ (b : HilbertBasis ℕ ℝ (Native.Ltwo G)) (e : ℕ → ℝ), Monotone e → e 0 = 0 →
    (∀ n, Native.resolvent G A (b n) = (e n + 1)⁻¹ • b n) → 96 / 25 < e 6

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

/-- A resolvent eigenvector at a nonnegative spectral value gives a weak eigenvector. -/
theorem mem_eigenspace {x : ℝ} (hx : 0 ≤ x) {v : Native.Ltwo G}
    (hv : Native.resolvent G A v = (x + 1)⁻¹ • v) : v ∈ eigenspaceAt G A x := by
  change v ∈ Native.eigenspace G A x
  rw [Native.eigenspace_eq_shift G A x hx, Module.End.mem_eigenspace_iff]
  exact hv

/-- Read the weak eigenspace equation using the form and value of the counted basis. -/
theorem eigenspace_weak (x : ℝ) (v : Native.Ltwo G) (hv : v ∈ eigenspaceAt G A x) :
    ∃ u : Native.Hone G A, Native.value G A u = v ∧
      ∀ t, Native.energy G A u t = x * ⟪v, Native.value G A t⟫_ℝ := by
  letI := gR
  letI := Native.metricC1 G
  obtain ⟨u, hu, hDirichlet⟩ := EigenRegularityNative.eigenspace_weak G A hv
  refine ⟨u, (Native.value_eq_source G A u).trans hu, fun t => ?_⟩
  rw [Native.value_eq_source G A t]
  exact (LocalMaximalitySourceRayleigh.energy_apply G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u t).trans (hDirichlet t)

end NativeForm

private abbrev G := geometry markedComparison
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)

set_option maxHeartbeats 2000000 in
/-- A counted sixth-slot bound on this native resolvent supplies the marked
multiplicity and a rotation intertwiner onto the actual first eigenspace. -/
theorem first_multiplicity_of_sixth_slot
    (hSixth : SixthSlot G A) :
    Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3 ∧
      BolzaSpectralInput.lambdaB G A < 96 / 25 ∧
      ∃ T : RhoLiftBase.Intertwiner markedComparison, T ≠ 0 ∧
        LinearMap.range T.toLinearMap = BolzaSpectralInput.eigenspace G A := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  obtain ⟨b, e, w, hm, h0, h1, hb, hw, hForm, hMean, hCount⟩ := Native.exists_basis G A
  have hbEig (n : ℕ) : b n ∈ eigenspaceAt G A (e n) :=
    mem_eigenspace G A (h0.ge.trans (hm n.zero_le)) (hb n)
  have hFinite (x : ℝ) : FiniteDimensional ℝ (eigenspaceAt G A x) :=
    ThinPartSourceOperator.compact_eigenspace_finite G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A x
  obtain ⟨N⟩ := KYBall.OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hmid⟩ := KYBall.OctagonMarkedDeveloping.exists_axis_comparison N
  obtain ⟨u, hCov, hBounds⟩ := KYBall.NativeMarkedTrialUpper.exists_trial_bounds_of_cross
    G A F hc hmid KYBall.KleinResidualLoadTrialBound.wedge_cross_nonpos
  have hSector := NativeRotationSector.mem_of_covariant G A u hCov 0
  have hMapped : Native.value G A (u 0) ∈ (NativeRotationSector.rhoSector G A).map (Native.value G A) :=
    Submodule.mem_map_of_mem hSector
  have hIso := (NativeOctahedralRows.rhoSector_le_isotypic_of_geometry markedComparison A) hMapped
  have hTrialMean := hMean (Native.value G A (u 0))
    (NativeRotationSector.covariant_integral_zero G A u hCov 0)
  have hTrialBound : Native.energy G A (u 0) (u 0) < 96 / 25 * ‖Native.value G A (u 0)‖ ^ 2 :=
    ((hBounds 0).2.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (hBounds 0).1)).trans_eq
      (congrArg (fun y : Native.Ltwo G => (96 / 25 : ℝ) * ‖y‖ ^ 2)
        (Native.value_eq_source G A (u 0)).symm)
  obtain ⟨hDim, hUpper, T, hT, hRange⟩ := FirstTripleNative.first_eigenspace_rho A
    (Native.value G A) (Native.energy G A) (Native.energy_symmetric G A) (Native.energy_nonneg G A)
    b e w hw hForm hm h0 h1 (hSixth b e hm h0 hb) hbEig (eigenspace_weak G A) hFinite (u 0) hIso hTrialMean hTrialBound
  have hFirst := FirstValue.firstValue_eq_slot_one G A e hm h0 h1 hCount hDim
  change Module.finrank ℝ (eigenspaceAt G A (BolzaSpectralInput.lambdaB G A)) = 3 ∧
    BolzaSpectralInput.lambdaB G A < 96 / 25 ∧
    ∃ T : RhoLiftBase.Intertwiner markedComparison, T ≠ 0 ∧
      LinearMap.range T.toLinearMap = eigenspaceAt G A (BolzaSpectralInput.lambdaB G A)
  rw [hFirst]
  exact ⟨hDim, hUpper, T, hT, hRange⟩

#print axioms mem_eigenspace
#print axioms eigenspace_weak
#print axioms first_multiplicity_of_sixth_slot

end Bolza.SpectralTrace.FirstTripleMarked

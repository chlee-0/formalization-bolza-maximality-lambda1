/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedFirstResidual
import Bolza.KYBall.TrialEnergyBound
import Bolza.KYBall.NativeMarkedTrialUpper
import Bolza.SpectralTrace.FirstMultiplicityJoin
import Bolza.SpectralTrace.WitnessRotationGap

/-! Use the aligned native projection and the sector gap for the lower
endpoint of the first enclosure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FirstEnclosureSector

open Bundle GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open BolzaSpectralInput (lambdaB lower upper)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "H" => Reference.H1 G A
local notation "Eng" => Reference.energy G A
local notation "M" => Reference.mass G A
local notation "value" => Reference.value G A

set_option maxHeartbeats 1600000 in
/-- The residual and the sector gap suffice for the lower endpoint on the
same native first eigenspace. -/
theorem first_lower_of_gap_of_finrank
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3)
    (gap : TheoryTop.Marked.Gap.NativeGap G A) : lower ≤ lambdaB G A := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hg
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  obtain ⟨E, hE, _, hON⟩ := T3NativeBaselineActual.orthonormal_eigenframe_of_finrank G A hdim
  obtain ⟨_, h, r, _, _, hS, hpS, hh, hr, hweak⟩ :=
    NativeMarkedFirstResidual.exists_marked_unit_column_of_finrank G A hdim F hc hm E hE hON 0
  have unit_norm (u : H) (hu : M u u = 1) : ‖value u‖ = 1 := by
    change ⟪value u, value u⟫_ℝ = 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hu)
  have hhu := unit_norm h hh
  have hTest := hweak h
  rw [hh, mul_one] at hTest
  have hrNorm : ‖r‖ ≤ (48 / 1000000000 : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hr.trans (by norm_num))
  have hUpper := real_inner_le_norm r (value h)
  have hLower := (abs_le.mp (abs_real_inner_le_norm r (value h))).1
  rw [hhu, mul_one] at hUpper hLower
  have hEnergy : Eng h h < 8 := by linarith only [hTest, hUpper, hrNorm]
  have hEnergyLower : (3.83888726 : ℝ) - 48 / 1000000000 ≤ Eng h h := by
    linarith only [hTest, hLower, hrNorm]
  let q := FormTrialProjection.proj M E h
  let p := (Real.sqrt (M q q))⁻¹ • q
  obtain ⟨hpE, hp, hAlign, hGap⟩ :=
    NativeMarkedFirstResidual.aligned_projection_of_gap G A gap E hE hON h hh hEnergy hS hpS
  obtain ⟨u, hu, hEig⟩ := SpectralTrace.EigenRegularityNative.eigenspace_weak G A
    (e := lambdaB G A) hpE
  have hup : u = p := Subtype.ext hu
  have heig (v : H) : Eng p v = lambdaB G A * M p v := by
    calc
      Eng p v = Eng u v := congrArg (fun w : H => Eng w v) hup.symm
      _ = lambdaB G A * M p v := by
        rw [HLineMinMax.energy_eq_dirichlet]
        exact hEig v
  have hErrors := ResidualError.native_ky_errors p h (lambdaB G A)
    hp hh hAlign heig hGap r hr hweak
  have hSym (v w : H) : Eng v w = Eng w v :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hg A v w
  have hPos (v : H) : 0 ≤ Eng v v :=
    LocalMaximalitySourceRayleigh.energy_nonneg G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hg A v
  let V : H →ₗ[ℝ] Lp ℝ 2 (BolzaSpectralInput.nativeVolume G) :=
    LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hg A
  have hEigInner (t : H) : Eng p t = lambdaB G A * ⟪V p, V t⟫_ℝ := heig t
  exact TrialEnergyBound.first_lower (D := Eng) (val := V) (h := h) (p := p)
    (lam := lambdaB G A) hSym hPos hhu (unit_norm p hp) hEigInner hErrors.2 hEnergyLower

theorem first_lower_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A) : lower ≤ lambdaB G A :=
  first_lower_of_gap_of_finrank G A (SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A) gap

/-- The lower endpoint using the baseline rotation gap. -/
theorem first_lower : lower ≤ lambdaB G A :=
  first_lower_of_gap G A (SpectralTrace.WitnessRotationGap.native_gap G A)

/-- The first enclosure from the first eigenspace dimension and the rotation-sector gap. -/
theorem first_enclosure_of_gap_of_finrank
    (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3)
    (gap : TheoryTop.Marked.Gap.NativeGap G A) :
    lower ≤ lambdaB G A ∧ lambdaB G A ≤ upper :=
  ⟨first_lower_of_gap_of_finrank G A hdim gap,
    (NativeMarkedTrialUpper.first_upper G A).trans (by norm_num [upper])⟩

/-- The enclosure from the rotation-sector gap. -/
theorem first_enclosure_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A) :
    lower ≤ lambdaB G A ∧ lambdaB G A ≤ upper :=
  first_enclosure_of_gap_of_finrank G A (SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A) gap

/-- The full enclosure using multiplicity and the baseline rotation gap. -/
theorem first_enclosure : lower ≤ lambdaB G A ∧ lambdaB G A ≤ upper :=
  first_enclosure_of_gap G A (SpectralTrace.WitnessRotationGap.native_gap G A)

end Bolza.KYBall.FirstEnclosureSector

#print axioms Bolza.KYBall.FirstEnclosureSector.first_lower
#print axioms Bolza.KYBall.FirstEnclosureSector.first_enclosure

set_option pp.fullNames true in
#print axioms Bolza.KYBall.FirstEnclosureSector.first_enclosure_of_gap

#print axioms Bolza.KYBall.FirstEnclosureSector.first_lower_of_gap_of_finrank
#print axioms Bolza.KYBall.FirstEnclosureSector.first_enclosure_of_gap_of_finrank

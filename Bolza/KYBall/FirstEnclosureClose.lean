/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialGlobalWeak
import Bolza.KYBall.NativeMarkedResidualInclusion
import Bolza.KYBall.HLineMinMax

/-! The marked octagon residual identifies the first eigenvalue using
multiplicity and fourth-value separation. The sharp upper bound is a
separate premise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FirstEnclosureClose

open GluedCurve MeasureTheory Set WPNativeBolzaEvaluation
open scoped UpperHalfPlane InnerProductSpace ENNReal
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open Bundle
open scoped ContDiff Manifold
open BolzaSpectralInput (nativeVolume lambdaB eigenspace fourthValue cutoff lower upper)
open SpectralTrace.EigenRegularityNative (eigenspaceAt eigenspace_weak)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

private theorem energy_symm (v w : Reference.H1 G A) : Reference.energy G A v w = Reference.energy G A w v := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A v w

theorem first_pos : 0 < lambdaB G A := by
  letI := gR
  exact ThinPartSourceThin.firstValue_pos G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

/-- The multiplicity and fourth-value bounds give the energy gap on mean-zero functions orthogonal to the first eigenspace. -/
theorem gap_of_multiplicity (hlt : lambdaB G A < cutoff) (hd : 3 ≤ Module.finrank ℝ (eigenspace G A)) (hfour : cutoff ≤ fourthValue G A)
    (u : Reference.H1 G A) (hmean : (∫ p, Reference.value G A u p ∂nativeVolume G) = 0)
    (hu : Reference.value G A u ∈ (eigenspace G A)ᗮ) :
    cutoff * ‖Reference.value G A u‖ ^ 2 ≤ Reference.energy G A u u := by
  rw [HLineMinMax.energy_eq_dirichlet]
  letI := gR
  have h := ThinPartFormMinMax.source_first_triplet_full G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A
    (lambdaB G A) cutoff (first_pos G A) hlt hd hfour
  exact h.2.2 u hmean hu

set_option maxHeartbeats 1600000 in
/-- A positive eigenvalue below the cutoff is the first value. -/
theorem eigenvalue_eq_first (hlt : lambdaB G A < cutoff) (hd : 3 ≤ Module.finrank ℝ (eigenspace G A)) (hfour : cutoff ≤ fourthValue G A)
    {ν : ℝ} (hpos : 0 < ν) (hcut : ν < cutoff) (hdim : 0 < Module.finrank ℝ (eigenspaceAt G A ν)) : ν = lambdaB G A := by
  letI := gR
  letI : Nontrivial (eigenspaceAt G A ν) := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : eigenspaceAt G A ν)
  have hv0 : v ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨w, hw, hweak⟩ := eigenspace_weak G A hv
  have hE (t : Reference.H1 G A) : Reference.energy G A w t = ν * ⟪v, Reference.value G A t⟫_ℝ := by
    rw [HLineMinMax.energy_eq_dirichlet]
    exact hweak t
  by_contra hνne
  have hmean : (∫ p, Reference.value G A w p ∂nativeVolume G) = 0 := by
    have h := ThinPartFourthMinMax.source_eigen_mean G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A ν hpos.ne' hv
    have h' := (ThinPartFourthMinMax.sourceZeroMean_iff G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG _).mp h
    rw [show Reference.value G A w = v from hw]
    exact h'
  have horth : Reference.value G A w ∈ (eigenspace G A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hx' : x ∈ eigenspaceAt G A (lambdaB G A) := hx
    obtain ⟨y, hy, hyweak⟩ := eigenspace_weak G A hx'
    have h1 : Reference.energy G A y w = lambdaB G A * ⟪x, Reference.value G A w⟫_ℝ := by
      rw [HLineMinMax.energy_eq_dirichlet]
      exact hyweak w
    have h2 := hE y
    rw [energy_symm G A w y, h1, show Reference.value G A y = x from hy, show Reference.value G A w = v from hw,
      real_inner_comm x v] at h2
    rw [show Reference.value G A w = v from hw]
    have h3 : (ν - lambdaB G A) * ⟪x, v⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hνne)
  have hgap := gap_of_multiplicity G A hlt hd hfour w hmean horth
  rw [hE w, show Reference.value G A w = v from hw, real_inner_self_eq_norm_sq] at hgap
  exact (mul_lt_mul_of_pos_right hcut (pow_pos (norm_pos_iff.mpr hv0) 2)).not_ge hgap

/-- The residual gives `3.83888721 < lambdaB G A` if the first value is below the cutoff, its multiplicity is at least three and the fourth value is at least the cutoff. -/
theorem first_value_gt (hlt : lambdaB G A < cutoff) (hd : 3 ≤ Module.finrank ℝ (eigenspace G A)) (hfour : cutoff ≤ fourthValue G A) :
    3.83888721 < lambdaB G A := by
  obtain ⟨u, r, hu, hr, hweak⟩ := NativeMarkedTrialGlobalWeak.exists_axis_normalized_frame_residual G A 0
  have hnorm : ‖Reference.value G A u‖ = 1 := by
    change inner ℝ (Reference.value G A u) (Reference.value G A u) = 1 at hu
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hu)
  have hδ : (0 : ℝ) < 1 / 20000000 := by norm_num
  have hrδ : ‖r‖ < 1 / 20000000 := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (hr.trans_lt (by norm_num))
  obtain ⟨ν, hnear, hdim⟩ := NativeMarkedResidualInclusion.exists_near_of_weak_residual G A u r 3.83888726 _ hδ hnorm hrδ hweak
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hnear
  have hν : (3.83888721 : ℝ) < ν := by linarith only [hlo]
  have hid := eigenvalue_eq_first G A hlt hd hfour (by linarith only [hν])
    ((by linarith only [hhi] : ν < 3.83888731).trans (by norm_num [cutoff])) hdim
  exact hid ▸ hν

/-- The established comparison with the two marks discharges the mark hypotheses of the first-value bound. -/
theorem of_marks {z : ℝ} (h : ∀ {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N)),
    CenterMark F → MidpointMark F → lambdaB G A ≤ z) : lambdaB G A ≤ z := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  exact h F hc hm

/-- The upper bound, multiplicity at least three and the fourth-value bound imply the first eigenvalue enclosure. -/
theorem first_enclosure (hupper : lambdaB G A ≤ 3.83888726) (hd : 3 ≤ Module.finrank ℝ (eigenspace G A))
    (hfour : cutoff ≤ fourthValue G A) : lower ≤ lambdaB G A ∧ lambdaB G A ≤ upper :=
  ⟨(by norm_num [lower] : lower ≤ 3.83888721).trans
    (first_value_gt G A (hupper.trans_lt (by norm_num [cutoff])) hd hfour).le, hupper.trans (by norm_num [upper])⟩

end Bolza.KYBall.FirstEnclosureClose

#print axioms Bolza.KYBall.FirstEnclosureClose.first_pos
#print axioms Bolza.KYBall.FirstEnclosureClose.gap_of_multiplicity
#print axioms Bolza.KYBall.FirstEnclosureClose.eigenvalue_eq_first
#print axioms Bolza.KYBall.FirstEnclosureClose.first_value_gt
#print axioms Bolza.KYBall.FirstEnclosureClose.of_marks
#print axioms Bolza.KYBall.FirstEnclosureClose.first_enclosure

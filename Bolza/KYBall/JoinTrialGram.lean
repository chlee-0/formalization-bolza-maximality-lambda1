/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinWeightCoordinates
import Bolza.KYBall.TripleGram
import Bolza.AntipodalFrame

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinTrialGram

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation Budgets
open scoped Manifold ContDiff BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

private abbrev phiLift (P : Inputs.Frame G A) (i : Fin 3) :=
  Reference.lift G A (P.phi i) (P.smooth i)

private abbrev zLift (P : Inputs.Frame G A) (i : Fin 3) :=
  Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i)

private theorem mass_symmetric (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u v : Reference.H1 G A) : Reference.mass G A u v = Reference.mass G A v u := by
  change inner ℝ (Reference.value G A u) (Reference.value G A v) =
    inner ℝ (Reference.value G A v) (Reference.value G A u)
  exact real_inner_comm _ _

private theorem mass_lift (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (f g : Space → ℝ) (hf : Reference.Smooth f) (hg : Reference.Smooth g) :
    Reference.mass G A (Reference.lift G A f hf) (Reference.lift G A g hg) =
      ∫ p, f p * g p ∂BolzaSpectralInput.nativeVolume G := by
  change inner ℝ (Reference.value G A (Reference.lift G A f hf))
    (Reference.value G A (Reference.lift G A g hg)) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A f hf,
    T3AxialBaseline.liftSmooth_ae G A g hg] with p hp hq
  change Reference.value G A (Reference.lift G A f hf) p = f p at hp
  change Reference.value G A (Reference.lift G A g hg) p = g p at hq
  rw [hp, hq]
  exact Real.inner_apply _ _

private theorem z_sum (P : Inputs.Frame G A) : ∑ i, zLift P i = 0 := by
  rw [Fin.sum_univ_three]
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  apply Subtype.ext
  let v : Fin 3 → Lp ℝ 2 (BolzaSpectralInput.nativeVolume G) :=
    fun i => Reference.value G A (zLift P i)
  change v 0 + v 1 + v 2 = 0
  apply Lp.ext
  have hz (i : Fin 3) : (v i : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G] Inputs.Z P i :=
    T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P i) (Inputs.smooth_Z P i)
  filter_upwards [Lp.coeFn_add (v 0 + v 1) (v 2), Lp.coeFn_add (v 0) (v 1),
    Lp.coeFn_zero ℝ 2 (BolzaSpectralInput.nativeVolume G), hz 0, hz 1, hz 2] with
    p hA hB h0 hz0 hz1 hz2
  simp only [Pi.add_apply, Pi.zero_apply] at hA hB h0
  rw [hA, hB, h0, hz0, hz1, hz2]
  change (P.phi 1 p ^ 2 - P.phi 2 p ^ 2) + (P.phi 2 p ^ 2 - P.phi 0 p ^ 2) +
    (P.phi 0 p ^ 2 - P.phi 1 p ^ 2) = 0
  ring

private theorem z_cycle (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    Inputs.Z P i (GeneratorTransport.Generator.cycle.homeomorph p) = Inputs.Z P (i + 2) p := by
  have h (j : Fin 3) :
      P.phi j (GeneratorTransport.Generator.cycle.homeomorph p) = P.phi (j + 2) p := by
    rw [P.rotation]
    fin_cases j <;> norm_num [SphereGeneratorAction.matrix, Octahedral.cycle, Fin.sum_univ_three]
  simp only [Inputs.Z, h, add_right_comm i 1 2]

private theorem z_mass_cycle (P : Inputs.Frame G A) (i j : Fin 3) :
    Reference.mass G A (zLift P i) (zLift P j) =
      Reference.mass G A (zLift P (i + 2)) (zLift P (j + 2)) := by
  let F := GeneratorTransport.Generator.cycle.homeomorph.toMeasurableEquiv
  let μ := BolzaSpectralInput.nativeVolume G
  have hvol : μ = LocalMaximalityCurveModelVolume.realAtlasVolume G.metric :=
    LocalMaximalityCurveDensityTransport.sourceVolume_eq_native G.metric G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
  have hF : MeasurePreserving F μ μ := by
    rw [hvol]
    exact T3NativeWPGenerators.native_measurePreserving G .cycle
  simp only [zLift, mass_lift]
  have hI := hF.integral_comp' (fun p => Inputs.Z P i p * Inputs.Z P j p)
  change (∫ p, Inputs.Z P i (GeneratorTransport.Generator.cycle.homeomorph p) *
    Inputs.Z P j (GeneratorTransport.Generator.cycle.homeomorph p) ∂μ) =
      (∫ p, Inputs.Z P i p * Inputs.Z P j p ∂μ) at hI
  simpa only [z_cycle] using hI.symm

private theorem z_mass_perm (P : Inputs.Frame G A) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    Reference.mass G A (zLift P (σ i)) (zLift P (σ j)) =
      Reference.mass G A (zLift P i) (zLift P j) := by
  let M (a b : Fin 3) := Reference.mass G A (zLift P a) (zLift P b)
  have hC (a b : Fin 3) : M a b = M (a + 2) (b + 2) := z_mass_cycle P a b
  have hQ : M 1 0 = M 0 1 := mass_symmetric G A _ _
  have hdiag (a : Fin 3) : M a a = M 0 0 := by
    fin_cases a
    · rfl
    · exact hC 1 1
    · exact (hC 2 2).trans (hC 1 1)
  have hoff (a b : Fin 3) (hab : a ≠ b) : M a b = M 0 1 := by
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · rfl
    · exact (hC 0 2).trans ((hC 2 1).trans hQ)
    · exact hQ
    · exact (hab rfl).elim
    · exact hC 1 2
    · exact (hC 2 0).trans (hC 1 2)
    · exact (hC 2 1).trans hQ
    · exact (hab rfl).elim
  change M (σ i) (σ j) = M i j
  by_cases hij : i = j
  · subst j
    exact (hdiag (σ i)).trans (hdiag i).symm
  · exact (hoff _ _ (fun h => hij (σ.injective h))).trans (hoff i j hij).symm

private theorem mass_cross_zero (P : Inputs.Frame G A) (i j : Fin 3) :
    Reference.mass G A (phiLift P i) (zLift P j) = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hg
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  obtain ⟨_, ch, _, _, _, hmap, _⟩ := AntipodalFrame.antipodal_frame G A
  let F := Antipodal.homeomorph.toMeasurableEquiv
  have hF : MeasurePreserving F (BolzaSpectralInput.nativeVolume G)
      (BolzaSpectralInput.nativeVolume G) := by
    have hp := ch.preserving
    rwa [show (ch.map : Space → Space) = (F : Space → Space) from funext hmap] at hp
  have hI := hF.integral_comp' (fun p => P.phi i p * Inputs.Z P j p)
  have he (p : Space) : (P.phi i (F p) * Inputs.Z P j (F p)) = -(P.phi i p * Inputs.Z P j p) := by
    change P.phi i (Antipodal.antipodal p) * Inputs.Z P j (Antipodal.antipodal p) = _
    simp only [Inputs.Z, P.odd, neg_pow_two, neg_mul]
  change (∫ p, P.phi i (F p) * Inputs.Z P j (F p) ∂BolzaSpectralInput.nativeVolume G) =
    (∫ p, P.phi i p * Inputs.Z P j p ∂BolzaSpectralInput.nativeVolume G) at hI
  simp only [he, integral_neg] at hI
  simp only [phiLift, zLift, mass_lift]
  linarith only [hI]

private theorem trial_entry (P : Inputs.Frame G A) (x : Triple) (i j : Fin 3) :
    Reference.mass G A (trial P x i) (trial P x j) =
      (if i = j then 1 else 0) +
        Reference.mass G A ((-x i) • zLift P i) ((-x j) • zLift P j) := by
  have hphi : Reference.mass G A (phiLift P i) (phiLift P j) =
      if i = j then 1 else 0 := orthonormal_iff_ite.mp P.ortho i j
  have hrev := (mass_symmetric G A (zLift P i) (phiLift P j)).trans (mass_cross_zero P j i)
  change Reference.mass G A (phiLift P i - x i • zLift P i)
    (phiLift P j - x j • zLift P j) = _
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hphi, hrev, mass_cross_zero]
  ring

/-- The KY Gram identity for the literal trial and reference mass on the native cover. -/
theorem trial_ref_mass (P : Inputs.Frame G A) (x e : Triple) :
    trialRefMass P x e = 3 + Inputs.NZ P 0 * h x e := by
  have hU (i : Fin 3) : U e i i = 0 := by
    fin_cases i <;> simp [U, O, Matrix.smul_apply]
  have hg := TripleGram.weighted_quadratic (Reference.mass G A) (zLift P) (z_sum P)
    (z_mass_perm P) (U e) hU x
  have hdiag : Reference.mass G A (zLift P 0) (zLift P 0) = Inputs.NZ P 0 := by
    simp only [zLift, mass_lift, Inputs.NZ, pow_two]
  rw [hdiag] at hg
  have hh : TripleGram.height (U e) x = h x e := by
    have hquad : (∑ i, ∑ j, x i * U e i j * x j) = quad (U e) x := by
      unfold quad
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    exact congrArg (fun q : ℝ => TraceQuadSlot.sq x - q / 2) hquad
  calc
    trialRefMass P x e =
        (W e).trace + TripleGram.weightedPairing (Reference.mass G A) (W e)
          (fun i => (-x i) • zLift P i) (fun i => (-x i) • zLift P i) := by
      simp only [trialRefMass, WeightedTrace.pair, trial_entry, TripleGram.weightedPairing,
        mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Matrix.trace, Matrix.diag_apply]
    _ = _ := by
      rw [JoinWeightCoordinates.trace_eq]
      rw [show W e = 1 + U e by rfl, hg, hh]

end Bolza.KYBall.JoinTrialGram

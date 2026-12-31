/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.AntipodalChange

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.MassIdentity

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped BigOperators ContDiff ENNReal Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

private abbrev vol (G : Geometry) := BolzaSpectralInput.nativeVolume G

/-- The scalar representative of the corrected H1 trial in KY. -/
def trialValue (P : Inputs.Frame G A) (x : Budgets.Triple) (i : Fin 3) (p : Space) : ℝ :=
  P.phi i p - x i * Inputs.Z P i p

theorem trialValue_continuous (P : Inputs.Frame G A) (x : Budgets.Triple) (i : Fin 3) :
    Continuous (trialValue P x i) :=
  (P.smooth i).continuous.sub (continuous_const.mul (Inputs.smooth_Z P i).continuous)

private theorem trial_value_ae (P : Inputs.Frame G A) (x : Budgets.Triple) (i : Fin 3) :
    (Reference.value G A (Budgets.trial P x i) : Space → ℝ) =ᵐ[vol G] trialValue P x i := by
  let a := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  let b := Reference.value G A (Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i))
  change ((a - x i • b : Lp ℝ 2 (vol G)) : Space → ℝ) =ᵐ[vol G] trialValue P x i
  filter_upwards [Lp.coeFn_sub a (x i • b), Lp.coeFn_smul (x i) b,
    T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i),
    T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P i) (Inputs.smooth_Z P i)] with p hs ht ha hb
  change a p = P.phi i p at ha
  change b p = Inputs.Z P i p at hb
  simp only [trialValue, hs, ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha, hb]

theorem native_memLp (G : Geometry) (p : ℝ≥0∞) (f : Space → ℝ) (hf : Continuous f) :
    MemLp f p (BolzaSpectralInput.nativeVolume G) := by
  letI nativeFinite : IsFiniteMeasure (vol G) := LocalMaximalityModelSourceTrial.finite_volume (gC := G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection G.localDiffeo
      G.pullback)
  letI exponentTop : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have h : MemLp f ⊤ (vol G) :=
    ContinuousMap.memLp (p := ⊤) (vol G) ℝ (⟨f, hf⟩ : C(Space, ℝ))
  exact h.mono_exponent le_top

theorem native_integrable (G : Geometry) (f : Space → ℝ) (hf : Continuous f) :
    Integrable f (BolzaSpectralInput.nativeVolume G) :=
  memLp_one_iff_integrable.mp (native_memLp G 1 f hf)

theorem antipodal_preserving (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    MeasurePreserving Antipodal.antipodal (BolzaSpectralInput.nativeVolume G)
      (BolzaSpectralInput.nativeVolume G) := by
  obtain ⟨_, ch, _, _, _, hmap, _⟩ := AntipodalChange.antipodal_change G A
  have hm := ch.preserving
  rwa [show (ch.map : Space → Space) = Antipodal.antipodal from funext hmap] at hm

private theorem integral_phi_zero (P : Inputs.Frame G A) (i : Fin 3) :
    (∫ p, P.phi i p ∂vol G) = 0 := by
  have h := (antipodal_preserving G A).integral_comp Antipodal.homeomorph.measurableEmbedding
    (P.phi i)
  change (∫ p, P.phi i (Antipodal.antipodal p) ∂vol G) = (∫ p, P.phi i p ∂vol G) at h
  rw [integral_congr_ae (ae_of_all _ fun p => P.odd p i), integral_neg] at h
  linarith only [h]

theorem integral_phi_mul (P : Inputs.Frame G A) (i j : Fin 3) :
    (∫ p, P.phi i p * P.phi j p ∂BolzaSpectralInput.nativeVolume G) =
      if i = j then 1 else 0 := by
  let a := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  let b := Reference.value G A (Reference.lift G A (P.phi j) (P.smooth j))
  calc
    _ = inner ℝ a b := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i),
        T3AxialBaseline.liftSmooth_ae G A (P.phi j) (P.smooth j)] with p hp hq
      change a p = P.phi i p at hp
      change b p = P.phi j p at hq
      simp [RCLike.inner_apply, hp, hq, mul_comm]
    _ = _ := orthonormal_iff_ite.mp P.ortho i j

private theorem integral_phi_sq (P : Inputs.Frame G A) (i : Fin 3) :
    (∫ p, P.phi i p ^ 2 ∂vol G) = 1 := by
  simpa [pow_two] using integral_phi_mul P i i

/-- Reference centring uses antipodal oddness of the frame and its unit diagonal masses. -/
theorem trial_mean_zero (P : Inputs.Frame G A) (x : Budgets.Triple) (i : Fin 3) :
    (∫ p, trialValue P x i p ∂BolzaSpectralInput.nativeVolume G) = 0 := by
  have hz : Integrable (Inputs.Z P i) (vol G) :=
    native_integrable G _ (Inputs.smooth_Z P i).continuous
  have hsq (j : Fin 3) : Integrable (fun p => P.phi j p ^ 2) (vol G) :=
    native_integrable G _ ((P.smooth j).continuous.pow 2)
  have hmean : (∫ p, Inputs.Z P i p ∂vol G) = 0 := by
    unfold Inputs.Z
    simp only [integral_sub (hsq (i + 1)) (hsq (i + 2)), integral_phi_sq, sub_self]
  have hphi := native_integrable G (P.phi i) (P.smooth i).continuous
  have hx : Integrable (fun p => x i * Inputs.Z P i p) (vol G) := hz.const_mul _
  unfold trialValue
  rw [integral_sub hphi hx, integral_const_mul, integral_phi_zero, hmean, mul_zero, sub_zero]

variable {x y : Budgets.Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

theorem density_continuous (m : MemberCover G x y hS hs) : Continuous (Surface.density m) := by
  letI baseMetric := G.metric
  letI continuousMetric := T3NativeH1Coefficient.metric_continuous G
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  exact (LocalMaximalityCurveDensityRegularity.areaRatio_C1 (Surface.localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
    G.compatible G.assembled m.phi hi.2.2.1 G.projection m.prh G.localDiffeo m.smh
    G.pullback m.hgh (T3NativeWPCover.surjective G)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective m.Γh m.prh m.eh m.eph)).continuous

theorem d_continuous (m : MemberCover G x y hS hs) : Continuous (Surface.d m) :=
  (density_continuous m).sub continuous_const

private theorem integral_density_sub (m : MemberCover G x y hS hs)
    (f : Space → ℝ) (hf : Continuous f) :
    (∫ p, Surface.d m p * f p ∂vol G) =
      (∫ p, Surface.density m p * f p ∂vol G) - (∫ p, f p ∂vol G) := by
  have hprod : Integrable (fun p => Surface.density m p * f p) (vol G) :=
    native_integrable G _ ((density_continuous m).mul hf)
  calc
    _ = ∫ p, Surface.density m p * f p - f p ∂vol G :=
      integral_congr_ae (ae_of_all _ fun p => by rw [Surface.d, sub_mul, one_mul])
    _ = _ := integral_sub hprod (native_integrable G f hf)

theorem integral_d_zero (m : MemberCover G x y hS hs) (ha : Surface.MemberArea m)
    (hA : Reference.ReferenceArea G) :
    (∫ p, Surface.d m p ∂BolzaSpectralInput.nativeVolume G) = 0 := by
  unfold Surface.MemberArea at ha
  unfold Reference.ReferenceArea at hA
  have h := integral_density_sub m (fun _ => 1) continuous_const
  simpa only [mul_one, ha, hA, sub_self] using h

private theorem reference_entry (P : Inputs.Frame G A) (i j : Fin 3) :
    Reference.mass G A (Budgets.trial P x i) (Budgets.trial P x j) =
      ∫ p, trialValue P x i p * trialValue P x j p ∂vol G := by
  change inner ℝ (Reference.value G A (Budgets.trial P x i))
    (Reference.value G A (Budgets.trial P x j)) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trial_value_ae P x i, trial_value_ae P x j] with p hp hq
  simp [RCLike.inner_apply, hp, hq, mul_comm]

variable {m : MemberCover G x y hS hs}

private theorem entry_loss (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (ha : Surface.MemberArea m) (i j : Fin 3) :
    Reference.mass G A (Budgets.trial P x i) (Budgets.trial P x j) -
        SchurMass.form forms.mass (Reference.one G A) (Budgets.trial P x i) (Budgets.trial P x j) =
      -(∫ p, Surface.d m p * (trialValue P x i p * trialValue P x j p) ∂vol G) +
        (∫ p, Surface.d m p * trialValue P x i p ∂vol G) *
        (∫ p, Surface.d m p * trialValue P x j p ∂vol G) / (4 * Real.pi) := by
  have hv (a : Fin 3) :
      (∫ p, Surface.density m p * Reference.value G A (Budgets.trial P x a) p ∂vol G) =
      (∫ p, Surface.d m p * trialValue P x a p ∂vol G) := by
    rw [integral_density_sub m _ (trialValue_continuous P x a), trial_mean_zero,
      sub_zero]
    apply integral_congr_ae
    filter_upwards [trial_value_ae P x a] with p hp
    rw [hp]
  have huv :
      (∫ p, Surface.density m p *
        (Reference.value G A (Budgets.trial P x i) p *
          Reference.value G A (Budgets.trial P x j) p) ∂vol G) =
      (∫ p, Surface.density m p * (trialValue P x i p * trialValue P x j p) ∂vol G) := by
    apply integral_congr_ae
    filter_upwards [trial_value_ae P x i, trial_value_ae P x j] with p hp hq
    rw [hp, hq]
  have hprod := integral_density_sub m (fun p => trialValue P x i p * trialValue P x j p)
    ((trialValue_continuous P x i).mul (trialValue_continuous P x j))
  rw [reference_entry P, Surface.centered_entry_of_area forms ha, hv, hv, huv, hprod]
  ring

theorem integral_quad_mul (G : Geometry) (W : Budgets.Mat)
    (v : Fin 3 → Space → ℝ) (q : Space → ℝ) (hv : ∀ i, Continuous (v i))
    (hq : Continuous q) :
    (∫ p, q p * Budgets.quad W (fun i => v i p) ∂BolzaSpectralInput.nativeVolume G) =
      ∑ i, ∑ j, W i j * ∫ p, q p * (v i p * v j p) ∂BolzaSpectralInput.nativeVolume G := by
  have h (i j : Fin 3) : Integrable (fun p => W i j * (q p * (v i p * v j p))) (vol G) :=
    native_integrable G _ (continuous_const.mul (hq.mul ((hv i).mul (hv j))))
  have heq (p : Space) :
      q p * Budgets.quad W (fun i => v i p) =
        ∑ i, ∑ j, W i j * (q p * (v i p * v j p)) := by
    simp only [Budgets.quad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [integral_congr_ae (ae_of_all _ heq),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp only [integral_const_mul]

/-- The reference trace is the integrated pointwise weighted square, in native volume. -/
theorem trial_refMass (P : Inputs.Frame G A) (x e : Budgets.Triple) :
    Budgets.trialRefMass P x e =
      ∫ p, Budgets.quad (Budgets.W e) (fun i => trialValue P x i p)
        ∂BolzaSpectralInput.nativeVolume G := by
  have h := integral_quad_mul G (Budgets.W e) (trialValue P x) (fun _ => 1)
    (trialValue_continuous P x) continuous_const
  simp only [one_mul] at h
  simpa only [Budgets.trialRefMass, WeightedTrace.pair, reference_entry P] using h.symm

/-- The actual weighted Schur mass has precisely the source's density and centring loss. -/
theorem trial_mass_loss (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (e : Budgets.Triple) (ha : Surface.MemberArea m) :
    Budgets.trialRefMass P x e - Budgets.trialMass forms P e =
      -(∫ p, Surface.d m p * Budgets.quad (Budgets.W e) (fun i => trialValue P x i p)
        ∂BolzaSpectralInput.nativeVolume G) +
      Budgets.quad (Budgets.W e) (fun i =>
        ∫ p, Surface.d m p * trialValue P x i p ∂BolzaSpectralInput.nativeVolume G) /
        (4 * Real.pi) := by
  rw [integral_quad_mul G (Budgets.W e) (trialValue P x) (Surface.d m)
    (trialValue_continuous P x) (d_continuous m)]
  simp only [Budgets.trialRefMass, Budgets.trialMass, WeightedTrace.pair, Budgets.quad]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, entry_loss forms P ha, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_div]
  refine congrArg (fun center : ℝ =>
    -(∑ i : Fin 3, ∑ j : Fin 3, Budgets.W e i j *
      ∫ p, Surface.d m p * (trialValue P x i p * trialValue P x j p) ∂vol G) + center) ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Bolza.KYBall.MassIdentity

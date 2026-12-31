/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference

/-! Residual transfer in the native mass and Dirichlet forms, for
the eigenfunction errors of KY. The gap is used on the
orthogonal remainder in the symmetry class of the trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.ResidualError

open Bundle GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private theorem remainder_bounds {m e γ z δ : ℝ}
    (hm : 0 ≤ m) (hz : 0 ≤ z) (hγ : z < γ) (hδ : 0 ≤ δ)
    (hgap : γ * m ≤ e) (hres : e - z * m ≤ δ * Real.sqrt m) :
    m ≤ (δ / (γ - z)) ^ 2 ∧ e ≤ γ * (δ / (γ - z)) ^ 2 := by
  have hk : 0 < γ - z := sub_pos.mpr hγ
  have hR : 0 ≤ δ / (γ - z) := div_nonneg hδ hk.le
  have hs : Real.sqrt m ≤ δ / (γ - z) := by
    by_cases hzero : Real.sqrt m = 0
    · simpa only [hzero] using hR
    have hp : 0 < Real.sqrt m := (Real.sqrt_nonneg m).lt_of_ne' hzero
    apply (le_div_iff₀ hk).2
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      Real.sqrt m * (Real.sqrt m * (γ - z)) =
          (γ - z) * (Real.sqrt m * Real.sqrt m) := by ring
      _ = (γ - z) * m := by rw [Real.mul_self_sqrt hm]
      _ ≤ Real.sqrt m * δ := by
        rw [mul_comm (Real.sqrt m) δ]
        linarith
  have hmass : m ≤ (δ / (γ - z)) ^ 2 := by
    rw [← Real.sq_sqrt hm]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg m) hs 2
  refine ⟨hmass, ?_⟩
  have hmul : δ = (γ - z) * (δ / (γ - z)) := by field_simp [hk.ne'] <;> ring
  calc
    e ≤ z * m + δ * Real.sqrt m := by linarith
    _ ≤ z * (δ / (γ - z)) ^ 2 + δ * (δ / (γ - z)) :=
      add_le_add (mul_le_mul_of_nonneg_left hmass hz) (mul_le_mul_of_nonneg_left hs hδ)
    _ = z * (δ / (γ - z)) ^ 2 + ((γ - z) * (δ / (γ - z))) * (δ / (γ - z)) :=
      congrArg (fun x => z * (δ / (γ - z)) ^ 2 + x * (δ / (γ - z))) hmul
    _ = _ := by ring

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem form_split (B : LinearMap.BilinForm ℝ V) (p b : V) (c : ℝ)
    (hpb : B p b = 0) (hbp : B b p = 0) :
    B (c • p + b) (c • p + b) = c ^ 2 * B p p + B b b := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hpb, hbp, mul_zero, zero_add, add_zero]
  ring

/-- A weak residual tested on the orthogonal remainder suffices for the
squared mass and Dirichlet errors to the aligned unit eigenvector. -/
theorem errors_of_residual_test (D M : LinearMap.BilinForm ℝ V) (p h : V)
    (lam γ z δ : ℝ) (hz : 0 ≤ z) (hγ : z < γ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hM : ∀ v, 0 ≤ M v v) (hMs : ∀ u v, M u v = M v u)
    (hDs : ∀ u v, D u v = D v u)
    (hp : M p p = 1) (hh : M h h = 1) (halign : 0 ≤ M p h)
    (heig : ∀ v, D p v = lam * M p v)
    (hgap : let b := h - M p h • p; γ * M b b ≤ D b b)
    (hres : let b := h - M p h • p; D h b - z * M h b ≤ δ * Real.sqrt (M b b)) :
    M (h - p) (h - p) ≤ (δ / (γ - z)) ^ 2 + (δ / (γ - z)) ^ 4 ∧
    D (h - p) (h - p) ≤ γ * (δ / (γ - z)) ^ 2 + lam * (δ / (γ - z)) ^ 4 := by
  let c := M p h
  let b := h - c • p
  let R := δ / (γ - z)
  have hdec : h = c • p + b := by simp [b]
  have hMb : M p b = 0 := by simp [b, c, hp]
  have hMbp : M b p = 0 := (hMs b p).trans hMb
  have hDb : D p b = 0 := by rw [heig, hMb, mul_zero]
  have hDbp : D b p = 0 := (hDs b p).trans hDb
  have hnorm : c ^ 2 + M b b = 1 := by
    simpa only [hp, mul_one] using (form_split M p b c hMb hMbp).symm.trans
      ((congrArg₂ (fun x y => M x y) hdec.symm hdec.symm).trans hh)
  have hc0 : 0 ≤ c := halign
  have hc1 : c ≤ 1 := by nlinarith only [hnorm, hM b, sq_nonneg (c - 1)]
  have hcorr : 1 - c ≤ M b b := by
    nlinarith only [hnorm, mul_nonneg hc0 (sub_nonneg.mpr hc1)]
  have htest : D b b - z * M b b ≤ δ * Real.sqrt (M b b) := by
    change D h b - z * M h b ≤ _ at hres
    conv at hres => lhs; rw [hdec]
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hMb, hDb, mul_zero, zero_add] using hres
  obtain ⟨hm, he⟩ := remainder_bounds (hM b) hz hγ hδ hgap htest
  have hcorrSq : (c - 1) ^ 2 ≤ R ^ 4 := by
    have hbnd : (1 - c) ^ 2 ≤ (R ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hc1) (hcorr.trans hm) 2
    nlinarith only [hbnd]
  have hdiff : h - p = (c - 1) • p + b := by
    calc
      _ = (c • p + b) - p := congrArg (fun v => v - p) hdec
      _ = _ := by
        rw [sub_smul, one_smul]
        abel
  rw [hdiff, form_split M p b (c - 1) hMb hMbp, form_split D p b (c - 1) hDb hDbp]
  simp only [heig p, hp, mul_one]
  have hcorrEnergy : (c - 1) ^ 2 * lam ≤ lam * R ^ 4 := by
    simpa only [mul_comm ((c - 1) ^ 2) lam] using mul_le_mul_of_nonneg_left hcorrSq hlam
  constructor
  · calc
      (c - 1) ^ 2 + M b b ≤ R ^ 4 + R ^ 2 := add_le_add hcorrSq hm
      _ = _ := add_comm _ _
  · calc
      (c - 1) ^ 2 * lam + D b b ≤ lam * R ^ 4 + γ * R ^ 2 := add_le_add hcorrEnergy he
      _ = _ := add_comm _ _

end Forms

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A
local notation "val" => Reference.value G A

private theorem native_eigenvalue_bounds (p h : Reference.H1 G A) (lam : ℝ)
    (hp : M p p = 1) (hh : M h h = 1)
    (heig : ∀ v, D p v = lam * M p v)
    (hgap : let b := h - M p h • p; 8 * M b b ≤ D b b)
    (r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (hr : ‖r‖ ≤ (48 / 1000000000 : ℝ))
    (hweak : ∀ v, D h v - (3.83888726 : ℝ) * M h v = inner ℝ r (val v)) :
    0 ≤ lam ∧ lam ≤ 4 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hCover := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo
    hCover (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun x : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hdiag (v : Reference.H1 G A) : M v v = ‖val v‖ ^ 2 :=
    LocalMaximalitySourceRayleigh.mass_diag G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A v
  have hMs (u v : Reference.H1 G A) : M u v = M v u :=
    LocalMaximalitySourceRayleigh.mass_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A u v
  have hDs (u v : Reference.H1 G A) : D u v = D v u :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A u v
  have hnonneg : 0 ≤ D p p :=
    LocalMaximalitySourceRayleigh.energy_nonneg G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A p
  rw [heig p, hp, mul_one] at hnonneg
  refine ⟨hnonneg, ?_⟩
  have hunit : ‖val h‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← hdiag h, hh, one_pow]
  have hsmall : D h h < 4 := by
    have hres := real_inner_le_norm r (val h)
    rw [hunit, mul_one] at hres
    have he := hweak h
    rw [hh, mul_one] at he
    linarith only [hres, he, hr]
  let c := M p h
  let b := h - c • p
  have hdec : c • p + b = h := by simp [b]
  have hMp : M p b = 0 := by simp [b, c, hp]
  have hDp : D p b = 0 := by rw [heig b, hMp, mul_zero]
  have hmass := form_split M p b c hMp ((hMs b p).trans hMp)
  rw [hdec, hp, hh, mul_one] at hmass
  have henergy := form_split D p b c hDp ((hDs b p).trans hDp)
  rw [hdec, heig p, hp, mul_one] at henergy
  have hb : 0 ≤ M b b := (hdiag b).symm ▸ sq_nonneg ‖val b‖
  change 8 * M b b ≤ D b b at hgap
  by_contra! hlarge
  have hc := mul_le_mul_of_nonneg_left hlarge.le (sq_nonneg c)
  linarith only [hmass, henergy, hgap, hb, hc, hsmall]

/-- Evaluate the weak residual on the reference eigenfunction. This
gives the projected equation in the same native L² space as the
uniform error estimate. -/
theorem native_projected_residual (p h : Reference.H1 G A) (lam z : ℝ)
    (e r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) (hval : val h = val p + e)
    (heig : ∀ v, D p v = lam * M p v)
    (hweak : ∀ v, D h v - z * M h v = inner ℝ r (val v)) :
    (lam - z) * inner ℝ (val p) (val p + e) = inner ℝ r (val p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hCover := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo
    hCover (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun x : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hD : D h p = D p h :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A h p
  have hM : M h p = M p h :=
    LocalMaximalitySourceRayleigh.mass_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A h p
  have hTest := hweak p
  rw [hD, heig h, hM, ← sub_mul] at hTest
  change (lam - z) * inner ℝ (val p) (val h) = inner ℝ r (val p) at hTest
  rw [hval] at hTest
  exact hTest

/-- Transfer an L² operator residual on the actual native measure. The two
errors use exactly the forms of `Reference`. -/
theorem native_errors (p h : Reference.H1 G A) (lam γ z δ : ℝ)
    (hz : 0 ≤ z) (hγ : z < γ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hp : M p p = 1) (hh : M h h = 1) (halign : 0 ≤ M p h)
    (heig : ∀ v, D p v = lam * M p v)
    (hgap : let b := h - M p h • p; γ * M b b ≤ D b b)
    (r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (hr : ‖r‖ ≤ δ) (hweak : ∀ v, D h v - z * M h v = inner ℝ r (val v)) :
    M (h - p) (h - p) ≤ (δ / (γ - z)) ^ 2 + (δ / (γ - z)) ^ 4 ∧
    D (h - p) (h - p) ≤ γ * (δ / (γ - z)) ^ 2 + lam * (δ / (γ - z)) ^ 4 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hCover := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo
    hCover (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hdiag (v : Reference.H1 G A) : M v v = ‖val v‖ ^ 2 :=
    LocalMaximalitySourceRayleigh.mass_diag G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A v
  have hMs (u v : Reference.H1 G A) : M u v = M v u :=
    LocalMaximalitySourceRayleigh.mass_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A u v
  have hDs (u v : Reference.H1 G A) : D u v = D v u :=
    LocalMaximalitySourceRayleigh.energy_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A u v
  apply errors_of_residual_test D M p h lam γ z δ hz hγ hδ hlam
    (fun v => (hdiag v).symm ▸ sq_nonneg ‖val v‖) hMs hDs hp hh halign heig hgap
  dsimp only
  rw [hweak, hdiag, Real.sqrt_sq (norm_nonneg _)]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- The exact squared residual bound of the residual trial gives the two
energy and mass budgets used by the signed rows, with class cutoff eight. -/
theorem native_ky_errors (p h : Reference.H1 G A) (lam : ℝ)
    (hp : M p p = 1) (hh : M h h = 1) (halign : 0 ≤ M p h)
    (heig : ∀ v, D p v = lam * M p v)
    (hgap : let b := h - M p h • p; 8 * M b b ≤ D b b)
    (r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (hr : ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ))
    (hweak : ∀ v, D h v - (3.83888726 : ℝ) * M h v = inner ℝ r (val v)) :
    M (h - p) (h - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
      D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2 := by
  have hr' : ‖r‖ ≤ (48 / 1000000000 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    exact hr.trans (by norm_num)
  obtain ⟨hlam, hlam4⟩ := native_eigenvalue_bounds p h lam hp hh heig hgap r hr' hweak
  obtain ⟨hm, he⟩ := native_errors p h lam 8 3.83888726 (48 / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) hlam hp hh halign heig hgap r hr' hweak
  refine ⟨hm.trans (by norm_num), he.trans ?_⟩
  let R : ℝ := (48 / 1000000000) / (8 - 3.83888726)
  have hmul : lam * R ^ 4 ≤ 4 * R ^ 4 :=
    mul_le_mul_of_nonneg_right hlam4 (by positivity)
  calc
    8 * R ^ 2 + lam * R ^ 4 ≤ 8 * R ^ 2 + 4 * R ^ 4 := add_le_add le_rfl hmul
    _ ≤ _ := by norm_num [R]

end Bolza.KYBall.ResidualError

#print axioms Bolza.KYBall.ResidualError.errors_of_residual_test
#print axioms Bolza.KYBall.ResidualError.native_projected_residual
#print axioms Bolza.KYBall.ResidualError.native_errors
#print axioms Bolza.KYBall.ResidualError.native_ky_errors

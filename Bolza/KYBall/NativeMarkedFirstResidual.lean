/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialGlobalWeak
import Bolza.KYBall.NativeMarkedTrialSector
import Bolza.KYBall.NativeResidualTransfer
import Bolza.NativeRotationSectorFrame
import Bolza.TheoryTop.Marked.Gap
import Bolza.SpectralTrace.FirstMultiplicityJoin

/-! Use the marked trial residual in its actual rotation sector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedFirstResidual

open Bundle GluedCurve MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedTrialAdmission (contMDiff_trial exists_trial_h1)
open NativeMarkedTrialFrameResidual (literalColumn closedFold_ae_eq_open)
open NativeMarkedTrialGlobalWeak (weak_of_marked_trial)
open NativeRotationSector (rhoSector RhoCovariant mem_of_covariant sector_mean_zero)
open FormTrialProjection (proj rem)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A
local notation "z⋆" => (3.83888726 : ℝ)

/-- Keep the normalized trial tied to the literal scalar and to the rotation
sector, and keep its projection in that sector by covariance. -/
theorem exists_marked_unit_column_of_finrank (hdim : Module.finrank ℝ (BolzaSpectralInput.eigenspace G A) = 3) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (E : Fin 3 → H₁) (hE : ∀ k, val (E k) ∈ BolzaSpectralInput.eigenspace G A)
    (hON : ∀ j k, M (E j) (E k) = if j = k then 1 else 0) (i : Fin 3) :
    ∃ (c : ℝ) (h : H₁) (r : Lp ℝ 2 μ),
      0 < c ∧ (fun x => c * trial G F hc hm (i + 1) x) =ᵐ[μ] (val h : Space → ℝ) ∧
      h ∈ rhoSector G A ∧ proj M E h ∈ rhoSector G A ∧ M h h = 1 ∧
      ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, D h t - z⋆ * M h t = inner ℝ r (val t) := by
  obtain ⟨e, _, he, H, hH⟩ := OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hc hm
  obtain ⟨u, hu⟩ := exists_trial_h1 G F hc hm A
  obtain ⟨L, hL⟩ := NativeMarkedTrialLoad.exists_load G H literalColumn
  let n := i + 1
  let c := (Real.sqrt (M (u n) (u n)))⁻¹
  let h := c • u n
  let r := c • (L n - z⋆ • val (u n))
  have hLoad : (L n : Space → ℝ) =ᵐ[μ] fun y =>
      OctagonTrialFold.extend (OctagonTriangleReadout.openSeed H OctagonTrialFaceLoads.load)
        (SphereGeneratorAction.coordinates y) n := hL n
  have hWeak := weak_of_marked_trial G A F hc hm e he H hH n (u n) (L n) (hu n) hLoad
  have hOpen (j : Fin 3) := (hu j).trans
    ((closedFold_ae_eq_open G F hc hm e he H hH).mono fun _ h => congrFun h j)
  have hScaled := NativeMarkedTrialResidual.normalize_scaled_of_marked_triangle
    F e H hH u L literalColumn n hOpen hL hWeak KleinResidualExactBound.wedge_bound
  have hC : RhoCovariant G A u := NativeMarkedTrialSector.covariant G A F hc hm u hu
  have hPC := NativeRotationSectorFrame.proj_covariant_of_finrank G A hdim E hE hON u hC
  have hProj : proj M E h = c • proj M E (u n) := by
    simp only [h, proj, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul, mul_comm]
  have hNonneg : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcpos : 0 < c := by
    by_contra! hc₀
    have hcEq := le_antisymm hc₀ hNonneg
    have hhUnit : M h h = 1 := hScaled.1
    simp [h, hcEq] at hhUnit
  refine ⟨c, h, r, hcpos, ?_, (rhoSector G A).smul_mem c (mem_of_covariant G A u hC n), ?_, hScaled⟩
  · change (fun x => c * trial G F hc hm n x) =ᵐ[μ] ((c • val (u n) : Lp ℝ 2 μ) : Space → ℝ)
    filter_upwards [(hu n).symm, Lp.coeFn_smul c (val (u n))] with x hx hs
    rw [hs, hx]
    rfl
  · rw [hProj]
    exact (rhoSector G A).smul_mem c (mem_of_covariant G A _ hPC n)

theorem exists_marked_unit_column {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (E : Fin 3 → H₁) (hE : ∀ k, val (E k) ∈ BolzaSpectralInput.eigenspace G A)
    (hON : ∀ j k, M (E j) (E k) = if j = k then 1 else 0) (i : Fin 3) :
    ∃ (c : ℝ) (h : H₁) (r : Lp ℝ 2 μ),
      0 < c ∧ (fun x => c * trial G F hc hm (i + 1) x) =ᵐ[μ] (val h : Space → ℝ) ∧
      h ∈ rhoSector G A ∧ proj M E h ∈ rhoSector G A ∧ M h h = 1 ∧
      ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, D h t - z⋆ * M h t = inner ℝ r (val t) :=
  exists_marked_unit_column_of_finrank G A (SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A) F hc hm E hE hON i

set_option maxHeartbeats 800000 in
/-- The mass projection of a unit trial with energy below eight is nonzero.
If both it and the trial are in the rotation sector, the orthogonal remainder
has the certified gap at ten, which supplies the required bound at eight. -/
theorem aligned_projection_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A)
    (E : Fin 3 → H₁) (hE : ∀ k, val (E k) ∈ BolzaSpectralInput.eigenspace G A)
    (hON : ∀ j k, M (E j) (E k) = if j = k then 1 else 0)
    (h : H₁) (hh : M h h = 1) (hEnergy : D h h < 8)
    (hS : h ∈ rhoSector G A) (hpS : proj M E h ∈ rhoSector G A) :
    let q := proj M E h
    let p := (Real.sqrt (M q q))⁻¹ • q
    val p ∈ BolzaSpectralInput.eigenspace G A ∧ M p p = 1 ∧
      0 ≤ M p h ∧ (let b := h - M p h • p; 8 * M b b ≤ D b b) := by
  let q := proj M E h
  let b := rem M E h
  letI : RiemannianBundle (fun x : Space => TangentSpace P x) :=
    LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hCover := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI : IsContMDiffRiemannianBundle P ω Plane (fun x : Space => TangentSpace P x) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo
      hCover (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun x : Space => TangentSpace P x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hSym (x y : H₁) : M x y = M y x :=
    LocalMaximalitySourceRayleigh.mass_symmetric G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo hCover A x y
  have hOrth (j : Fin 3) : M (E j) b = 0 := FormTrialProjection.M_E_rem M E hON hSym j h
  have hbS : b ∈ rhoSector G A := (rhoSector G A).sub_mem hS hpS
  have hGap : 10 * M b b ≤ D b b :=
    gap E hE hON b hbS
      (sector_mean_zero G A b hbS) hOrth
  have hDiag (u : H₁) : M u u = ‖val u‖ ^ 2 := by
    change inner ℝ (val u) (val u) = _
    exact real_inner_self_eq_norm_sq _
  have hq : q ≠ 0 := by
    intro hzero
    have hb : b = h := by change h - q = h; rw [hzero, sub_zero]
    rw [hb, hh] at hGap
    linarith
  have hvalq : val q ≠ 0 := by
    intro he
    exact hq (Subtype.ext he)
  have hMpos : 0 < M q q := by
    rw [hDiag]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvalq)
  let k := Real.sqrt (M q q)
  let p := k⁻¹ • q
  have hk : 0 < k := Real.sqrt_pos.mpr hMpos
  have hk2 : k ^ 2 = M q q := Real.sq_sqrt hMpos.le
  let V := LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hCover A
  have hqE : val q ∈ BolzaSpectralInput.eigenspace G A := by
    change V (∑ j, M (E j) h • E j) ∈ _
    rw [map_sum]
    exact (BolzaSpectralInput.eigenspace G A).sum_mem fun j _ => by
      rw [map_smul]
      exact (BolzaSpectralInput.eigenspace G A).smul_mem _ (hE j)
  have hpE : val p ∈ BolzaSpectralInput.eigenspace G A :=
    (BolzaSpectralInput.eigenspace G A).smul_mem _ hqE
  have hpUnit : M p p = 1 := by
    simp only [p, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, inv_pow, hk2, inv_mul_cancel₀ hMpos.ne']
  have hqb : M q b = 0 := by
    rw [show q = proj M E h from rfl, FormTrialProjection.form_proj_left]
    simp [hOrth]
  have hqh : M q h = M q q := by
    change M q (h - q) = 0 at hqb
    rw [map_sub, sub_eq_zero] at hqb
    exact hqb
  have hAlign : M p h = k := by
    calc
      M p h = k⁻¹ * M q q := by simp [p, hqh]
      _ = k⁻¹ * k ^ 2 := congrArg (fun x : ℝ => k⁻¹ * x) hk2.symm
      _ = k := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hRem : h - M p h • p = b := by
    change h - M p h • p = h - q
    rw [hAlign, show p = k⁻¹ • q from rfl, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  refine ⟨hpE, hpUnit, hAlign.symm ▸ hk.le, ?_⟩
  change 8 * M (h - M p h • p) (h - M p h • p) ≤ D _ _
  rw [hRem]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 10)
    (by rw [hDiag]; positivity)).trans hGap

/-- Obtain the mass, energy and uniform errors for the actual first-eigenfunction
projection of the marked trial, in the KY frame slot. -/
theorem errors_of_marked_column_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A)
    {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (E : Fin 3 → H₁) (hE : ∀ k, val (E k) ∈ BolzaSpectralInput.eigenspace G A)
    (hON : ∀ j k, M (E j) (E k) = if j = k then 1 else 0) (i : Fin 3) :
    ∃ (c : ℝ) (p h : H₁) (φ : Space → ℝ),
      0 < c ∧ (fun x => c * trial G F hc hm (i + 1) x) =ᵐ[μ] (val h : Space → ℝ) ∧ M h h = 1 ∧
      (let q := proj M E h; p = (Real.sqrt (M q q))⁻¹ • q) ∧
      val p ∈ BolzaSpectralInput.eigenspace G A ∧
      M p p = 1 ∧ Continuous φ ∧ φ =ᵐ[μ] (val p : Space → ℝ) ∧
      M (h - p) (h - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
      D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
      sSup (Set.range (fun x => |c * trial G F hc hm (i + 1) x - φ x|)) <
        (1 / 10000000 : ℝ) := by
  obtain ⟨c, h, r, hcpos, hRep, hS, hpS, hh, hR, hWeak⟩ :=
    exists_marked_unit_column G A F hc hm E hE hON i
  have hVal : ‖val h‖ = 1 := by
    have he : ‖val h‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, one_pow]
      exact hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he
  have hBound : ‖r‖ ≤ 48 / 1000000000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    exact hR.trans (by norm_num)
  have hEnergy : D h h < 8 := by
    have hTest := hWeak h
    have hInner := real_inner_le_norm r (val h)
    rw [hVal, mul_one] at hInner
    rw [hh, mul_one] at hTest
    linarith
  let q := proj M E h
  let p := (Real.sqrt (M q q))⁻¹ • q
  obtain ⟨hpE, hp, hAlign, hGap⟩ :=
    aligned_projection_of_gap G A gap E hE hON h hh hEnergy hS hpS
  have hReg : ContMDiff P IR 1 (fun x => c * trial G F hc hm (i + 1) x) :=
    contMDiff_const.mul (contMDiff_trial G F hc hm (i + 1))
  obtain ⟨φ, hφ, hφAE, hM, hD, hSup⟩ :=
    NativeResidualTransfer.errors_of_first_residual_trial p h hpE hp hh hAlign
      hGap r hR hWeak _ hRep hReg
  exact ⟨c, p, h, φ, hcpos, hRep, hh, rfl, hpE, hp, hφ, hφAE, hM, hD, hSup⟩

end Bolza.KYBall.NativeMarkedFirstResidual

#print axioms Bolza.KYBall.NativeMarkedFirstResidual.exists_marked_unit_column

set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedFirstResidual.aligned_projection_of_gap
set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedFirstResidual.errors_of_marked_column_of_gap

#print axioms Bolza.KYBall.NativeMarkedFirstResidual.exists_marked_unit_column_of_finrank

/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinWeakPairing
import Bolza.KYBall.NativeKleinWallPieces
import Bolza.KYBall.NativeTrialTestSupport
import Bolza.ThinPartMetricDivergence

/-!
# Flux cancellation in affine images of two closed Klein rectangles

The local step is the piecewise integration by parts in the KY comparison.

The chart application takes the branch germs, load readouts, and matching
differentials as inputs on the two closed pieces.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinAffineWallFlux

open MeasureTheory Set
open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartWeightedDivergence (divergence directional weightedDivergence)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)
open KleinTrialWall (flux)
open KleinTrialLaplacian (euler inverseMetricGradient laplacian)

/-- An affine change from the vertical reference coordinates to the Klein plane. -/
def affine (M : Plane ≃L[ℝ] Plane) (o : Plane) (p : Plane) : Plane :=
  M p + o

/-- Pull back the field by the inverse of the linear derivative of the affine map. -/
def pullField (M : Plane ≃L[ℝ] Plane) (o : Plane) (W : Plane → Plane) (p : Plane) : Plane :=
  M.symm (W (affine M o p))

private theorem affine_hasFDerivAt (M : Plane ≃L[ℝ] Plane) (o p : Plane) :
    HasFDerivAt (affine M o) M.toContinuousLinearMap p :=
  M.toContinuousLinearMap.hasFDerivAt.add_const o

private theorem affine_contDiff (M : Plane ≃L[ℝ] Plane) (o : Plane) :
    ContDiff ℝ 1 (affine M o) :=
  M.toContinuousLinearMap.contDiff.add contDiff_const

private theorem affine_injective (M : Plane ≃L[ℝ] Plane) (o : Plane) :
    Function.Injective (affine M o) :=
  fun x y h => M.injective (add_right_cancel (show M x + o = M y + o from h))

private theorem pullField_contDiffAt (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {W : Plane → Plane} {p : Plane} (hW : ContDiffAt ℝ 1 W (affine M o p)) :
    ContDiffAt ℝ 1 (pullField M o W) p :=
  M.symm.toContinuousLinearMap.contDiff.contDiffAt.comp p
    (hW.comp p (affine_contDiff M o).contDiffAt)

/-- The coordinate pairing with the pulled-back field is the original directional derivative. -/
theorem directional_pull (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {η : Plane → ℝ} (W : Plane → Plane) {p : Plane}
    (hη : DifferentiableAt ℝ η (affine M o p)) :
    directional (η ∘ affine M o) (pullField M o W) p =
      directional η W (affine M o p) := by
  simp only [directional, (hη.hasFDerivAt.comp p (affine_hasFDerivAt M o p)).fderiv]
  change fderiv ℝ η (affine M o p) (M (M.symm (W (affine M o p)))) = _
  rw [M.apply_symm_apply]

private theorem divergence_eq_trace {W : Plane → Plane} {p : Plane} {L : Plane →L[ℝ] Plane}
    (hW : HasFDerivAt W L p) : divergence W p = LinearMap.trace ℝ Plane L.toLinearMap := by
  rw [divergence, hW.fst.fderiv, hW.snd.fderiv, ThinPartMetricDivergence.trace_plane] <;> rfl

/-- The Jacobian of the pulled-back field is conjugate to the original Jacobian. -/
theorem divergence_pull (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {W : Plane → Plane} {p : Plane} (hW : DifferentiableAt ℝ W (affine M o p)) :
    divergence (pullField M o W) p = divergence W (affine M o p) := by
  have h := hW.hasFDerivAt.comp p (affine_hasFDerivAt M o p)
  have hPull := M.symm.toContinuousLinearMap.hasFDerivAt.comp p h
  rw [divergence_eq_trace (W := pullField M o W) hPull, divergence_eq_trace hW.hasFDerivAt]
  change LinearMap.trace ℝ Plane
    (M.symm.toLinearEquiv.conj (fderiv ℝ W (affine M o p)).toLinearMap) = _
  exact LinearMap.trace_conj' _ _

/-- Exact affine substitution for the ordinary plane volume. -/
theorem integral_affine_image (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {S : Set Plane} (hS : MeasurableSet S) (F : Plane → ℝ) :
    (∫ p in affine M o '' S, F p) =
      |LinearMap.det M.toLinearEquiv.toLinearMap| * ∫ p in S, F (affine M o p) := by
  have hdet : M.toContinuousLinearMap.det = LinearMap.det M.toLinearEquiv.toLinearMap := rfl
  rw [← hdet]
  simpa only [smul_eq_mul, integral_const_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane) hS
      (fun p _ => (affine_hasFDerivAt M o p).hasFDerivWithinAt)
      (affine_injective M o).injOn F)

private theorem integral_flux_pull (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {S : Set Plane} (hS : MeasurableSet S) (W : Plane → Plane) (η : Plane → ℝ)
    (hη : ContDiff ℝ 1 η) (hW : ∀ p ∈ affine M o '' S, ContDiffAt ℝ 1 W p) :
    (∫ p in affine M o '' S, η p * divergence W p + directional η W p) =
      |LinearMap.det M.toLinearEquiv.toLinearMap| *
        ∫ q in S, (η ∘ affine M o) q * divergence (pullField M o W) q +
          directional (η ∘ affine M o) (pullField M o W) q := by
  rw [integral_affine_image M o hS]
  congr 1
  apply setIntegral_congr_fun hS
  intro q hq
  simp only [Function.comp_apply]
  rw [divergence_pull M o ((hW _ (mem_image_of_mem _ hq)).differentiableAt one_ne_zero),
    directional_pull M o W (hη.differentiable one_ne_zero _)]

/-- The same affine map on both rectangles gives a common area factor.
The first components of the pulled-back fields determine the shared-wall flux. -/
theorem integral_by_parts_across_wall {a m b c h : ℝ}
    (M : Plane ≃L[ℝ] Plane) (o : Plane) (ham : a ≤ m) (hmb : m ≤ b) (hch : c ≤ h)
    (U V : Plane → Plane) (η : Plane → ℝ) (hη : ContDiff ℝ 1 η)
    (hU : ∀ p ∈ affine M o '' Icc ((a, c) : Plane) (m, h), ContDiffAt ℝ 1 U p)
    (hV : ∀ p ∈ affine M o '' Icc ((m, c) : Plane) (b, h), ContDiffAt ℝ 1 V p)
    (hLeft : ∀ y, η (affine M o (a, y)) = 0) (hRight : ∀ y, η (affine M o (b, y)) = 0)
    (hBottom : ∀ x, η (affine M o (x, c)) = 0) (hTop : ∀ x, η (affine M o (x, h)) = 0)
    (hWall : ∀ y ∈ Icc c h, (pullField M o U (m, y)).1 = (pullField M o V (m, y)).1) :
    (∫ p in affine M o '' Icc ((a, c) : Plane) (m, h),
        η p * divergence U p + directional η U p) +
      (∫ p in affine M o '' Icc ((m, c) : Plane) (b, h),
        η p * divergence V p + directional η V p) = 0 := by
  have hVertical := TrialWallFlux.integral_by_parts_across_wall ham hmb hch
    (pullField M o U) (pullField M o V) (η ∘ affine M o) (hη.comp (affine_contDiff M o))
    (fun p hp => pullField_contDiffAt M o (hU _ (mem_image_of_mem _ hp)))
    (fun p hp => pullField_contDiffAt M o (hV _ (mem_image_of_mem _ hp)))
    hLeft hRight hBottom hTop hWall
  rw [integral_flux_pull M o measurableSet_Icc U η hη hU,
    integral_flux_pull M o measurableSet_Icc V η hη hV,
    ← mul_add, hVertical, mul_zero]

-- The corresponding pointwise helpers in KleinTrialWall are private.
private theorem flux_contDiffAt {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (flux f) p := by
  have hd : ContDiffAt ℝ 1 d p :=
    ((contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub
      (contDiff_snd.mul contDiff_snd)).contDiffAt
  have hρ : ContDiffAt ℝ 1 areaDensity p :=
    contDiffAt_const.div (hd.mul (hd.sqrt hp.ne'))
      (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne')
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hGrad : ContDiffAt ℝ 1 (TrialWallLaplacian.gradient f) p :=
    (hdf.clm_apply contDiffAt_const).prodMk (hdf.clm_apply contDiffAt_const)
  have hEuler : ContDiffAt ℝ 1 (euler f) p := hdf.clm_apply contDiffAt_id
  exact hρ.smul (hd.smul (hGrad.sub (hEuler.smul contDiffAt_id)))

private theorem klein_integrand_eq (f η : Plane → ℝ) {p : Plane} (hp : 0 < d p) :
    directional η (flux f) p - areaDensity p * (η p * laplacian f p) =
      η p * divergence (flux f) p + directional η (flux f) p := by
  have hn : areaDensity p ≠ 0 :=
    one_div_ne_zero (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne')
  have hdiv : divergence (flux f) p = -areaDensity p * laplacian f p := by
    unfold laplacian weightedDivergence
    change divergence (flux f) p = -areaDensity p * -(divergence (flux f) p / areaDensity p)
    field_simp [hn] <;> ring
  rw [hdiv]
  ring

/-- Matching branch differentials give the Klein weak identity on the affine images.
The terms are the branch integrands of `NativeKleinWeakPairing.branch_setIntegral`. -/
theorem weak_across_wall {a m b c h : ℝ} (M : Plane ≃L[ℝ] Plane) (o : Plane)
    (ham : a ≤ m) (hmb : m ≤ b) (hch : c ≤ h)
    (f g η : Plane → ℝ) (hη : ContDiff ℝ 1 η) :
    let R₁ := affine M o '' Icc ((a, c) : Plane) (m, h)
    let R₂ := affine M o '' Icc ((m, c) : Plane) (b, h)
    (∀ p ∈ R₁, 0 < d p) → (∀ p ∈ R₂, 0 < d p) →
    (∀ p ∈ R₁, ContDiffAt ℝ 2 f p) → (∀ p ∈ R₂, ContDiffAt ℝ 2 g p) →
    (∀ y, η (affine M o (a, y)) = 0) → (∀ y, η (affine M o (b, y)) = 0) →
    (∀ x, η (affine M o (x, c)) = 0) → (∀ x, η (affine M o (x, h)) = 0) →
    (∀ y ∈ Icc c h, fderiv ℝ f (affine M o (m, y)) = fderiv ℝ g (affine M o (m, y))) →
    (∫ p in R₁, directional η (flux f) p - areaDensity p * (η p * laplacian f p)) +
      (∫ p in R₂, directional η (flux g) p - areaDensity p * (η p * laplacian g p)) = 0 := by
  intro R₁ R₂ hd₁ hd₂ hf hg hL hR hB hT hWall
  have hm₁ : MeasurableSet R₁ :=
    (isCompact_Icc.image (affine_contDiff M o).continuous).isClosed.measurableSet
  have hm₂ : MeasurableSet R₂ :=
    (isCompact_Icc.image (affine_contDiff M o).continuous).isClosed.measurableSet
  rw [setIntegral_congr_fun hm₁ (fun p hp => klein_integrand_eq f η (hd₁ p hp)),
    setIntegral_congr_fun hm₂ (fun p hp => klein_integrand_eq g η (hd₂ p hp))]
  exact integral_by_parts_across_wall M o ham hmb hch (flux f) (flux g) η hη
    (fun p hp => flux_contDiffAt (hd₁ p hp) (hf p hp))
    (fun p hp => flux_contDiffAt (hd₂ p hp) (hg p hp)) hL hR hB hT
    (fun y hy => by
      simp only [pullField, flux, inverseMetricGradient, TrialWallLaplacian.gradient, euler, hWall y hy])

private theorem affine_image_null (M : Plane ≃L[ℝ] Plane) (o : Plane)
    {S : Set Plane} (hS : MeasurableSet S) (hzero : (volume : Measure Plane) S = 0) :
    (volume : Measure Plane) (affine M o '' S) = 0 := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Plane) hS
    (fun p _ => (affine_hasFDerivAt M o p).hasFDerivWithinAt)
    (affine_injective M o).injOn (fun _ => 1)
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one, hzero, mul_zero] using h

private theorem affine_overlap_null {a m b c h : ℝ} (M : Plane ≃L[ℝ] Plane) (o : Plane) :
    (volume : Measure Plane)
      ((affine M o '' Icc ((a, c) : Plane) (m, h)) ∩
        (affine M o '' Icc ((m, c) : Plane) (b, h))) = 0 := by
  let line := ({m} : Set ℝ) ×ˢ (univ : Set ℝ)
  have hline : (volume : Measure Plane) line = 0 := by
    change ((volume : Measure ℝ).prod volume) (({m} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  apply measure_mono_null (t := affine M o '' line)
    _ (affine_image_null M o ((measurableSet_singleton m).prod MeasurableSet.univ) hline)
  rintro _ ⟨⟨p, hp, rfl⟩, q, hq, he⟩
  have hpq : q = p := affine_injective M o he
  subst q
  exact ⟨p, ⟨le_antisymm hp.2.1 hq.1.1, mem_univ _⟩, rfl⟩

open GluedCurve
open scoped InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open NativeKleinPatch (chart chart_target_subset)
open NativeKleinMetric (point)
open NativeTrialTestSupport (classicalGradient)
open Gap.GroundStateWeak (gradient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

private theorem native_overlap_null {a m b c h : ℝ} (M : Plane ≃L[ℝ] Plane) (o : Plane)
    (I : ℍ ≃ᵢ ℍ) (z : ℍ) (h₁ : affine M o '' Icc ((a, c) : Plane) (m, h) ⊆ (chart G I z).target)
    (h₂ : affine M o '' Icc ((m, c) : Plane) (b, h) ⊆ (chart G I z).target) :
    μ (((chart G I z).symm '' (affine M o '' Icc ((a, c) : Plane) (m, h))) ∩
      ((chart G I z).symm '' (affine M o '' Icc ((m, c) : Plane) (b, h)))) = 0 := by
  let C := chart G I z
  have hR₁ := (isCompact_Icc (a := ((a, c) : Plane)) (b := (m, h))).image
    (affine_contDiff M o).continuous
  have hR₂ := (isCompact_Icc (a := ((m, c) : Plane)) (b := (b, h))).image
    (affine_contDiff M o).continuous
  apply measure_mono_null _ (NativeKleinWallPieces.compact_piece_null G I z _
    (hR₁.inter_right hR₂.isClosed) (inter_subset_left.trans h₁)
    (affine_overlap_null M o))
  rintro _ ⟨⟨p, hp, rfl⟩, q, hq, he⟩
  have hpq : q = p := C.symm.injOn (h₂ hq) (h₁ hp) he
  exact ⟨p, ⟨hp, hpq ▸ hq⟩, rfl⟩

/-- The marked native weak equation for a test supported in the two affine pieces. -/
theorem weak_across_chart_wall (I : ℍ ≃ᵢ ℍ) (z : ℍ)
    (u v : H) (F : Lp ℝ 2 μ) (g t : Space → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    {a m b c h : ℝ} (M : Plane ≃L[ℝ] Plane) (o : Plane)
    (ham : a ≤ m) (hmb : m ≤ b) (hch : c ≤ h)
    (f₁ f₂ η : Plane → ℝ) (hη : ContDiff ℝ 1 η) :
    let C := chart G I z
    let R₁ := affine M o '' Icc ((a, c) : Plane) (m, h)
    let R₂ := affine M o '' Icc ((m, c) : Plane) (b, h)
    R₁ ⊆ C.target → R₂ ⊆ C.target →
    tsupport t ⊆ C.symm '' R₁ ∪ C.symm '' R₂ →
    (∀ p ∈ R₁, ContDiffAt ℝ 2 f₁ p) → (∀ p ∈ R₂, ContDiffAt ℝ 2 f₂ p) →
    (∀ y, η (affine M o (a, y)) = 0) → (∀ y, η (affine M o (b, y)) = 0) →
    (∀ x, η (affine M o (x, c)) = 0) → (∀ x, η (affine M o (x, h)) = 0) →
    (∀ y ∈ Icc c h, fderiv ℝ f₁ (affine M o (m, y)) = fderiv ℝ f₂ (affine M o (m, y))) →
    (∀ᵐ p ∂volume.restrict R₁, (g ∘ point G I) =ᶠ[𝓝 p] f₁) →
    (∀ᵐ p ∂volume.restrict R₂, (g ∘ point G I) =ᶠ[𝓝 p] f₂) →
    (∀ᵐ p ∂volume.restrict (R₁ ∪ R₂), (t ∘ point G I) =ᶠ[𝓝 p] η) →
    (∀ᵐ p ∂volume.restrict R₁, F (C.symm p) = laplacian f₁ p) →
    (∀ᵐ p ∂volume.restrict R₂, F (C.symm p) = laplacian f₂ p) →
    Reference.energy G A u v = inner ℝ F (val v) := by
  intro C R₁ R₂ h₁ h₂ hs hf₁ hf₂ hL hR hB hT hWall hG₁ hG₂ hTest hF₁ hF₂
  have hR₁ : IsCompact R₁ := isCompact_Icc.image (affine_contDiff M o).continuous
  have hR₂ : IsCompact R₂ := isCompact_Icc.image (affine_contDiff M o).continuous
  obtain ⟨hm₁, hs₁, he₁⟩ := NativeKleinWallPieces.compact_piece G I z R₁ hR₁ h₁
  obtain ⟨hm₂, hs₂, he₂⟩ := NativeKleinWallPieces.compact_piece G I z R₂ hR₂ h₂
  have hnull := native_overlap_null G M o I z h₁ h₂
  have hη₁ := (Measure.restrict_mono
    (subset_union_left : R₁ ⊆ R₁ ∪ R₂) le_rfl).absolutelyContinuous.ae_le hTest
  have hη₂ := (Measure.restrict_mono
    (subset_union_right : R₂ ⊆ R₁ ∪ R₂) le_rfl).absolutelyContinuous.ae_le hTest
  apply sub_eq_zero.mp
  rw [NativeTrialTestSupport.energy_sub_load_eq_add G A u v F t ht hv hval _ _ hm₂ hnull hs,
    NativeKleinWeakPairing.branch_setIntegral G A I z u v F g t f₁ η hg ht hu hv hval
      _ _ hm₁ hs₁ hR₁.isClosed.measurableSet he₁ hG₁ hη₁ hF₁,
    NativeKleinWeakPairing.branch_setIntegral G A I z u v F g t f₂ η hg ht hu hv hval
      _ _ hm₂ hs₂ hR₂.isClosed.measurableSet he₂ hG₂ hη₂ hF₂]
  exact weak_across_wall M o ham hmb hch f₁ f₂ η hη
    (fun p hp => chart_target_subset G I z (h₁ hp))
    (fun p hp => chart_target_subset G I z (h₂ hp))
    hf₁ hf₂ hL hR hB hT hWall

end Bolza.KYBall.KleinAffineWallFlux

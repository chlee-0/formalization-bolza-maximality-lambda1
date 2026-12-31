/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTriangleArea
import Bolza.KYBall.NativeKleinWedgeResidual
import Bolza.KYBall.NativeMarkedTrialLoad
import Bolza.KYBall.KleinResidualExactBound

/-! Native residual normalization for the actual marked triangle readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialResidual

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane InnerProductSpace
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open WPNativeBolzaEvaluation (Geometry)
open OctagonTrialFold (extend)
open OctagonTriangleReadout (readout openSeed openSeed_readout)
open OctagonTrialColumns (column)
open KleinTrialLaplacian (laplacian)
open KleinOctagonSquare (chi triangle)
open KleinResidualWedgeMoments (wedge)
open KleinResidualSideMass (sidePolynomial)
open KleinResidualSideLoad (sideLoad)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)

local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates

private theorem folded_sub_smul (H : reflectedRegion ≃ₜ (C).source)
    (f g : Plane → V) (z : ℝ) (x : V) :
    extend (openSeed H (fun p => f p - z • g p)) x =
      extend (openSeed H f) x - z • extend (openSeed H g) x := by
  have hseed (y : V) :
      openSeed H (fun p => f p - z • g p) y =
        openSeed H f y - z • openSeed H g y := by
    classical
    unfold openSeed
    split <;> rename_i h <;> simp [h]
  unfold OctagonTrialFold.extend
  dsimp only
  rw [hseed, map_sub, map_smul]

private theorem integrable_sq_of_ae {G : Geometry}
    (u : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) (f : Space → ℝ)
    (h : (u : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G] f) :
    Integrable (fun p => f p ^ 2) (BolzaSpectralInput.nativeVolume G) := by
  have hf := (memLp_congr_ae h).mp (Lp.memLp u)
  simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

/-- The marked coordinate transport fixes the branch values, squared integrals,
and the shifted load. The physical H¹ realization and weak equation are explicit. -/
theorem normalize_scaled_of_marked_triangle {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (e : ℍ ≃ᵢ ℍ) (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (u : Fin 3 → Reference.H1 G A) (L : Fin 3 → Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (hu : ∀ j, (Reference.value G A (u j) : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend (openSeed H (fun q k => column q (σ k))) (crd p) j)
    (hL : ∀ j, (L j : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend (openSeed H (fun q k => laplacian (fun w => column w (σ k)) q)) (crd p) j)
    (hweak : ∀ v, Reference.energy G A (u i) v = inner ℝ (L i) (Reference.value G A v))
    (hbound : (∫ p in wedge chi, sideLoad (3.83888726 : ℝ) p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, sidePolynomial p ^ 2) :
    let c := (Real.sqrt (Reference.mass G A (u i) (u i)))⁻¹
    let h := c • u i
    let r := c • (L i - (3.83888726 : ℝ) • Reference.value G A (u i))
    Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - (3.83888726 : ℝ) * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) := by
  let m : Plane → V := fun q k => column q (σ k)
  let d : Plane → V := fun q k => laplacian (fun w => column w (σ k)) q
  let z : ℝ := 3.83888726
  let residual : Plane → V := fun p => d p - z • m p
  have hR (j : Fin 3) :
      ((L j - z • Reference.value G A (u j) : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) :
        Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend (openSeed H residual) (crd p) j := by
    filter_upwards [Lp.coeFn_sub (L j) (z • Reference.value G A (u j)),
      Lp.coeFn_smul z (Reference.value G A (u j)), hu j, hL j] with p h₁ h₂ h₃ h₄
    simp only [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]
    rw [show extend (openSeed H residual) (crd p) =
      extend (openSeed H d) (crd p) - z • extend (openSeed H m) (crd p)
        from folded_sub_smul H d m z (crd p)]
    rfl
  exact NativeKleinWedgeResidual.normalize_scaled_of_wedge_bound_of_perm
    (u i) (L i) (openSeed H m) (openSeed H residual) i σ
    (readout H) (fderiv ℝ (readout H))
    (fun p hp => (OctagonTriangleArea.differentiableAt_readout G F e H hH hp).hasFDerivAt.hasFDerivWithinAt)
    (OctagonTriangleReadout.readout_bijOn H)
    (fun p hp => OctagonTriangleArea.areaDensity_readout G F e H hH hp)
    (fun p hp => openSeed_readout H m hp) (fun p hp => openSeed_readout H residual hp)
    (fun j => integrable_sq_of_ae _ _ (hu j)) (fun j => integrable_sq_of_ae _ _ (hR j))
    (hu i) (hR i) hweak hbound

/-- The marked triangle supplies a normalized trial and residual. -/
theorem normalize_of_marked_triangle {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (e : ℍ ≃ᵢ ℍ) (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (u : Fin 3 → Reference.H1 G A) (L : Fin 3 → Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (hu : ∀ j, (Reference.value G A (u j) : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend (openSeed H (fun q k => column q (σ k))) (crd p) j)
    (hL : ∀ j, (L j : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend (openSeed H (fun q k => laplacian (fun w => column w (σ k)) q)) (crd p) j)
    (hweak : ∀ v, Reference.energy G A (u i) v = inner ℝ (L i) (Reference.value G A v))
    (hbound : (∫ p in wedge chi, sideLoad (3.83888726 : ℝ) p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, sidePolynomial p ^ 2) :
    ∃ h : Reference.H1 G A, ∃ r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G),
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - (3.83888726 : ℝ) * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) :=
  ⟨_, _, normalize_scaled_of_marked_triangle F e H hH u L σ i hu hL hweak hbound⟩

/-- The verified wedge inequality gives the native residual bound for a marked
H¹ trial whose energy pairing is represented by the literal folded load. -/
theorem normalize_of_certified_triangle
    {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (e : ℍ ≃ᵢ ℍ) (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))
    (u : Fin 3 → Reference.H1 G A) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (hu : ∀ j, (Reference.value G A (u j) : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend (openSeed H (fun q k => column q (σ k))) (crd p) j)
    (hweak : ∀ v, Reference.energy G A (u i) v =
      ∫ p, extend (openSeed H (fun q k => laplacian (fun w => column w (σ k)) q)) (crd p) i *
        Reference.value G A v p ∂BolzaSpectralInput.nativeVolume G) :
    ∃ h : Reference.H1 G A, ∃ r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G),
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - (3.83888726 : ℝ) * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) := by
  obtain ⟨L, hL⟩ := NativeMarkedTrialLoad.exists_load G H σ
  apply normalize_of_marked_triangle F e H hH u L σ i hu hL _
    KleinResidualExactBound.wedge_bound
  intro v
  rw [hweak v, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hL i] with p hp
  rw [hp, RCLike.inner_apply]
  simp [mul_comm]

end Bolza.KYBall.NativeMarkedTrialResidual

#print axioms Bolza.KYBall.NativeMarkedTrialResidual.normalize_of_marked_triangle

#print axioms Bolza.KYBall.NativeMarkedTrialResidual.normalize_of_certified_triangle

#print axioms Bolza.KYBall.NativeMarkedTrialResidual.normalize_scaled_of_marked_triangle

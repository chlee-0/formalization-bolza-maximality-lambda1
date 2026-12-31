/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.NativeMarkedTrialResidual
import Bolza.KYBall.TrialEnergyBound

/-! Polarize the squared wedge moments at shifts (z) and (z-1) on
the same marked triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinWedgePolarization

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane BigOperators InnerProductSpace
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open WPNativeBolzaEvaluation (Geometry)
open OctagonTrialFold (extend)
open OctagonTriangleReadout (readout openSeed openSeed_readout readout_bijOn)
open OctagonTrialColumns (column)
open KleinTrialLaplacian (laplacian)
open KleinOctagonSquare (chi triangle)
open KleinResidualWedgeMoments (wedge integrableOn_wedge)
open KleinResidualSideMass (sidePolynomial)
open KleinResidualSideLoad (sideLoad)
open OctagonTrialCoordinates (inradiusSq)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open private folded_sub_smul integrable_sq_of_ae from Bolza.KYBall.NativeMarkedTrialResidual
open private norm_sq_of_ae from Bolza.KYBall.NativeKleinWedgeResidual
open private sidePolynomial_continuous from Bolza.KYBall.KleinResidualWedgeMassPos

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates

variable {G : Geometry} {N : Normalization}
  (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
  (H : reflectedRegion ≃ₜ (sheet).source)
  (hH : ∀ p : reflectedRegion, (H p : Space) = OctagonMarkedInterior.point G F (e p))

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "L2R" => Lp ℝ 2 μ

include hH

private theorem folded_norm (f : Plane → V) (v : Fin 3 → L2R)
    (hv : ∀ j, (v j : Space → ℝ) =ᵐ[μ] fun p => extend (openSeed H f) (crd p) j)
    (i : Fin 3) : ‖v i‖ ^ 2 = 32 * ∫ p in triangle, areaDensity p * ∑ j, f p j ^ 2 := by
  rw [norm_sq_of_ae _ _ (hv i)]
  exact NativeKleinChamberMoments.folded_integral_of_triangle G (openSeed H f) i
    (fun j => integrable_sq_of_ae _ _ (hv j)) (readout H) (fderiv ℝ (readout H))
    (fun p hp => (OctagonTriangleArea.differentiableAt_readout G F e H hH hp).hasFDerivAt.hasFDerivWithinAt)
    (readout_bijOn H) (fun p hp => OctagonTriangleArea.areaDensity_readout G F e H hH hp)
    f (fun p hp => openSeed_readout H f hp)

theorem marked_mass_norm (v : Fin 3 → L2R) (σ : Equiv.Perm (Fin 3))
    (hv : ∀ j, (v j : Space → ℝ) =ᵐ[μ] fun p => extend (openSeed H (fun q k => column q (σ k))) (crd p) j)
    (i : Fin 3) : ‖v i‖ ^ 2 = 32 * (inradiusSq * ∫ p in wedge chi, sidePolynomial p ^ 2) := by
  rw [folded_norm F e H hH _ v hv i]
  have hsum (p : Plane) : (∑ j : Fin 3, column p (σ j) ^ 2) = ∑ j : Fin 3, column p j ^ 2 :=
    Equiv.sum_comp σ (fun j => column p j ^ 2)
  simp_rw [hsum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => KleinChamberMomentIntegrable.column_mass_integrable j),
    KleinTrialChamberMass.summed_mass]

set_option maxHeartbeats 900000 in
theorem marked_inner (v L : Fin 3 → L2R) (σ : Equiv.Perm (Fin 3))
    (hv : ∀ j, (v j : Space → ℝ) =ᵐ[μ] fun p => extend (openSeed H (fun q k => column q (σ k))) (crd p) j)
    (hL : ∀ j, (L j : Space → ℝ) =ᵐ[μ]
      fun p => extend (openSeed H (fun q k => laplacian (fun w => column w (σ k)) q)) (crd p) j)
    (i : Fin 3) (z : ℝ) : inner ℝ (L i - z • v i) (v i) =
      32 * (inradiusSq * ∫ p in wedge chi, sideLoad z p * sidePolynomial p) := by
  let m : Plane → V := fun p j => column p (σ j)
  let d : Plane → V := fun p j => laplacian (fun w => column w (σ j)) p
  have hNorm (s : ℝ) : ‖L i - s • v i‖ ^ 2 =
      32 * (inradiusSq * ∫ p in wedge chi, sideLoad s p ^ 2) := by
    have hRep (j : Fin 3) : ((L j - s • v j : L2R) : Space → ℝ) =ᵐ[μ]
        fun p => extend (openSeed H (fun q => d q - s • m q)) (crd p) j := by
      filter_upwards [Lp.coeFn_sub (L j) (s • v j), Lp.coeFn_smul s (v j), hv j, hL j] with p h₁ h₂ h₃ h₄
      rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, folded_sub_smul H d m s (crd p)]
      rfl
    rw [folded_norm F e H hH _ (fun j => L j - s • v j) hRep i]
    have hsum (p : Plane) : (∑ j, (d p - s • m p) j ^ 2) =
        ∑ j : Fin 3, (laplacian (fun q => column q j) p - s * column p j) ^ 2 :=
      Equiv.sum_comp σ (fun j => (laplacian (fun q => column q j) p - s * column p j) ^ 2)
    simp_rw [hsum, Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => KleinChamberMomentIntegrable.column_residual_integrable s j),
      KleinTrialChamberResidual.summed_residual]
  have hχ : 0 < chi := by
    unfold chi
    exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have hPlus : L i - z • v i + v i = L i - (z - 1) • v i := by rw [sub_smul, one_smul]; abel
  have hSide : sideLoad (z - 1) = fun p => sideLoad z p + sidePolynomial p := by
    funext p
    unfold sideLoad
    ring
  have hMixed := TrialEnergyBound.inner_of_squares (ν := volume.restrict (wedge chi))
    (w := L i - z • v i) (u := v i) (C := 32 * inradiusSq)
    (L := sideLoad z) (Q := sidePolynomial)
    (integrableOn_wedge hχ ((KleinResidualSideLoad.sideLoad_continuous z).pow 2))
    (integrableOn_wedge hχ (sidePolynomial_continuous.pow 2))
    (integrableOn_wedge hχ ((KleinResidualSideLoad.sideLoad_continuous z).mul sidePolynomial_continuous))
    (by rw [hNorm z]; ring)
    (by rw [marked_mass_norm F e H hH v σ hv i]; ring)
    (by rw [hPlus, hNorm (z - 1), hSide]; ring)
  exact hMixed.trans (by ring)

end Bolza.KYBall.NativeKleinWedgePolarization

#print axioms Bolza.KYBall.NativeKleinWedgePolarization.marked_mass_norm
#print axioms Bolza.KYBall.NativeKleinWedgePolarization.marked_inner

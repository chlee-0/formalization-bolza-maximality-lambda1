/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinChamberMoments
import Bolza.KYBall.KleinChamberMomentIntegrable
import Bolza.KYBall.KleinTrialChamberMass
import Bolza.KYBall.KleinTrialChamberResidual
import Bolza.KYBall.KleinResidualWedgeMassPos
import Bolza.KYBall.TrialResidualNormalization

/-! The same first-sheet chart transports both native squared moments to the wedge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinWedgeResidual

open GluedCurve MeasureTheory Set WPNativeBolzaEvaluation
open scoped BigOperators InnerProductSpace
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open OctagonTrialFold (extend)
open KleinOctagonSquare (chi triangle)
open OctagonTrialColumns (column)
open KleinTrialLaplacian (laplacian)
open KleinResidualWedgeMoments (wedge)
open KleinResidualSideMass (sidePolynomial)
open KleinResidualSideLoad (sideLoad)
open OctagonTrialCoordinates (inradiusSq inradiusSq_pos)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

local notation "crd" => SphereGeneratorAction.coordinates
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain
local notation "sheet" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding 0
local notation "gm" => NativeChamberRecordDensity.gramDensity
local notation "z" => (3.83888726 : ℝ)

private theorem norm_sq_of_ae {G : Geometry} (v : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (f : Space → ℝ) (hf : (v : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G] f) :
    ‖v‖ ^ 2 = ∫ y, f y ^ 2 ∂BolzaSpectralInput.nativeVolume G := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  simp [hy, pow_two]

/-- Use the same native metric and chart for mass and shifted load.
The seed values use the native axis order specified by the column permutation. -/
theorem normalize_scaled_of_wedge_bound_of_perm {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (u : Reference.H1 G A) (F : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (seed shifted : V → V) (i : Fin 3) (σ : Equiv.Perm (Fin 3))
    (k : Plane → Plane) (dk : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt k (dk p) triangle p)
    (hbij : BijOn k triangle T)
    (hmetric : ∀ p ∈ triangle, |LinearMap.det (dk p).toLinearMap| * gm G (k p) =
      areaDensity p)
    (hMass : ∀ p ∈ triangle, seed (crd ((sheet).symm (k p))) = fun j => column p (σ j))
    (hResidual : ∀ p ∈ triangle, shifted (crd ((sheet).symm (k p))) =
      fun j => laplacian (fun q => column q (σ j)) p - z * column p (σ j))
    (hiMass : ∀ j, Integrable (fun p : Space => extend seed (crd p) j ^ 2)
        (BolzaSpectralInput.nativeVolume G))
    (hiResidual : ∀ j, Integrable (fun p : Space => extend shifted (crd p) j ^ 2)
        (BolzaSpectralInput.nativeVolume G))
    (hu : (Reference.value G A u : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend seed (crd p) i)
    (hF : ((F - z • Reference.value G A u : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) : Space → ℝ)
      =ᵐ[BolzaSpectralInput.nativeVolume G] fun p => extend shifted (crd p) i)
    (hload : ∀ t, Reference.energy G A u t = inner ℝ F (Reference.value G A t))
    (hbound : (∫ p in wedge chi, sideLoad z p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, sidePolynomial p ^ 2) :
    let c := (Real.sqrt (Reference.mass G A u u))⁻¹
    let h := c • u
    let r := c • (F - z • Reference.value G A u)
    Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - z * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) := by
  have hm : Reference.mass G A u u =
      32 * (inradiusSq * ∫ p in wedge chi, sidePolynomial p ^ 2) := by
    change inner ℝ (Reference.value G A u) (Reference.value G A u) = _
    rw [real_inner_self_eq_norm_sq, norm_sq_of_ae _ _ hu,
      NativeKleinChamberMoments.folded_integral_of_triangle G seed i hiMass k dk
        hderiv hbij hmetric _ hMass]
    have hsum (p : Plane) : (∑ j : Fin 3, column p (σ j) ^ 2) = ∑ j : Fin 3, column p j ^ 2 :=
      Equiv.sum_comp σ (fun j => column p j ^ 2)
    simp_rw [hsum]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => KleinChamberMomentIntegrable.column_mass_integrable j), KleinTrialChamberMass.summed_mass]
  have hr : ‖F - z • Reference.value G A u‖ ^ 2 =
      32 * (inradiusSq * ∫ p in wedge chi, sideLoad z p ^ 2) := by
    rw [norm_sq_of_ae _ _ hF,
      NativeKleinChamberMoments.folded_integral_of_triangle G shifted i hiResidual k dk
        hderiv hbij hmetric _ hResidual]
    have hsum (p : Plane) :
        (∑ j : Fin 3, (laplacian (fun q => column q (σ j)) p - z * column p (σ j)) ^ 2) =
          ∑ j : Fin 3, (laplacian (fun q => column q j) p - z * column p j) ^ 2 :=
      Equiv.sum_comp σ (fun j => (laplacian (fun q => column q j) p - z * column p j) ^ 2)
    simp_rw [hsum]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => KleinChamberMomentIntegrable.column_residual_integrable z j), KleinTrialChamberResidual.summed_residual]
  have hchi : 0 < chi := by
    unfold chi
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hmpos : 0 < Reference.mass G A u u := by
    rw [hm]
    exact mul_pos (by norm_num)
      (mul_pos inradiusSq_pos (KleinResidualWedgeMassPos.wedge_mass_pos hchi))
  have hn : ‖F - z • Reference.value G A u‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) * Reference.mass G A u u := by
    rw [hr, hm]
    calc
      _ ≤ 32 * (inradiusSq * ((23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, sidePolynomial p ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound inradiusSq_pos.le) (by norm_num)
      _ = _ := by ring
  exact TrialResidualNormalization.normalize u F hmpos hload hn

/-- The normalized trial and load exist under the permuted wedge hypotheses. -/
theorem normalize_of_wedge_bound_of_perm {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (u : Reference.H1 G A) (F : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (seed shifted : V → V) (i : Fin 3) (σ : Equiv.Perm (Fin 3))
    (k : Plane → Plane) (dk : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt k (dk p) triangle p)
    (hbij : BijOn k triangle T)
    (hmetric : ∀ p ∈ triangle, |LinearMap.det (dk p).toLinearMap| * gm G (k p) =
      areaDensity p)
    (hMass : ∀ p ∈ triangle, seed (crd ((sheet).symm (k p))) = fun j => column p (σ j))
    (hResidual : ∀ p ∈ triangle, shifted (crd ((sheet).symm (k p))) =
      fun j => laplacian (fun q => column q (σ j)) p - z * column p (σ j))
    (hiMass : ∀ j, Integrable (fun p : Space => extend seed (crd p) j ^ 2)
        (BolzaSpectralInput.nativeVolume G))
    (hiResidual : ∀ j, Integrable (fun p : Space => extend shifted (crd p) j ^ 2)
        (BolzaSpectralInput.nativeVolume G))
    (hu : (Reference.value G A u : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend seed (crd p) i)
    (hF : ((F - z • Reference.value G A u : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) : Space → ℝ)
      =ᵐ[BolzaSpectralInput.nativeVolume G] fun p => extend shifted (crd p) i)
    (hload : ∀ t, Reference.energy G A u t = inner ℝ F (Reference.value G A t))
    (hbound : (∫ p in wedge chi, sideLoad z p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, sidePolynomial p ^ 2) :
    ∃ h : Reference.H1 G A, ∃ r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G),
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - z * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) :=
  ⟨_, _, normalize_scaled_of_wedge_bound_of_perm u F seed shifted i σ k dk
    hderiv hbij hmetric hMass hResidual hiMass hiResidual hu hF hload hbound⟩

/-- Use the same native metric and chart for mass and shifted load.
The physical branch values and the weak equation remain explicit inputs. -/
theorem normalize_of_wedge_bound {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (u : Reference.H1 G A) (F : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G))
    (seed shifted : V → V) (i : Fin 3)
    (k : Plane → Plane) (dk : Plane → Plane →L[ℝ] Plane)
    (hderiv : ∀ p ∈ triangle, HasFDerivWithinAt k (dk p) triangle p)
    (hbij : BijOn k triangle T)
    (hmetric : ∀ p ∈ triangle, |LinearMap.det (dk p).toLinearMap| * gm G (k p) =
      areaDensity p)
    (hMass : ∀ p ∈ triangle, seed (crd ((sheet).symm (k p))) = column p)
    (hResidual : ∀ p ∈ triangle, shifted (crd ((sheet).symm (k p))) =
      fun j => laplacian (fun q => column q j) p - z * column p j)
    (hiMass : ∀ j, Integrable (fun p : Space => extend seed (crd p) j ^ 2)
        (BolzaSpectralInput.nativeVolume G))
    (hiResidual : ∀ j, Integrable (fun p : Space => extend shifted (crd p) j ^ 2)
        (BolzaSpectralInput.nativeVolume G))
    (hu : (Reference.value G A u : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G]
      fun p => extend seed (crd p) i)
    (hF : ((F - z • Reference.value G A u : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G)) : Space → ℝ)
      =ᵐ[BolzaSpectralInput.nativeVolume G] fun p => extend shifted (crd p) i)
    (hload : ∀ t, Reference.energy G A u t = inner ℝ F (Reference.value G A t))
    (hbound : (∫ p in wedge chi, sideLoad z p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, sidePolynomial p ^ 2) :
    ∃ h : Reference.H1 G A, ∃ r : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G),
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - z * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) :=
  normalize_of_wedge_bound_of_perm u F seed shifted i (Equiv.refl _) k dk
    hderiv hbij hmetric hMass hResidual hiMass hiResidual hu hF hload hbound

end Bolza.KYBall.NativeKleinWedgeResidual

#print axioms Bolza.KYBall.NativeKleinWedgeResidual.normalize_of_wedge_bound

#print axioms Bolza.KYBall.NativeKleinWedgeResidual.normalize_of_wedge_bound_of_perm

#print axioms Bolza.KYBall.NativeKleinWedgeResidual.normalize_scaled_of_wedge_bound_of_perm

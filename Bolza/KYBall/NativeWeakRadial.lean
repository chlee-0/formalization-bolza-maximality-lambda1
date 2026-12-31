/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeAnnularTransfer
import Bolza.KYBall.NativeAnnularTest
import Bolza.KYBall.NativeUpperPairGlobal
import Bolza.KYBall.NativeUpperSmooth
import Bolza.KYBall.CayleyAnnularFlux

/-! From a native weak Laplacian equation to the radial disk estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeWeakRadial

open GluedCurve MeasureTheory Metric Real Set
open scoped ContDiff InnerProductSpace UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenfunctionMultiplierDisk (upperCoordinates)
open NativeDiskTransfer (nativeL2)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

/-- The localized annular identity follows from the native weak
equation and a C¹ representative of the same H¹ element. -/
theorem annularIdentity (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (u : H) (f d : Space → ℝ) (hd : MemLp d 2 μ)
    (hu : (fun x => val u x) =ᵐ[μ] f)
    (hf : ContDiffOn ℝ 1 (f ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet)
    (hweak : ∀ v : H, Reference.energy G A u v = inner ℝ (hd.toLp d) (val v)) :
    NativeAnnularTransfer.AnnularIdentity (f ∘ G.projection) (d ∘ G.projection) := by
  intro z r hr ε hε
  have hend : r + ε < 1 := by linarith [hε.2]
  obtain ⟨t, ht, _, hpull, hlocal⟩ := NativeAnnularTest.weak_annular_test G A hG z u d hd
    hweak hr.1 hε.1 hend
  have htupper : ContDiffOn ℝ 1 (t ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet :=
    (NativeUpperSmooth.contDiffOn G ht).of_le (by simp)
  have hpair := NativeUpperPairGlobal.pairing_ae G A u (Reference.lift G A t ht) f t hu
    (T3AxialBaseline.liftSmooth_ae G A t ht) hf htupper
  have hflux := CayleyAnnularFlux.integral_eq_flux z (f := f ∘ G.projection)
    (t := t ∘ G.projection) hf htupper hr.1 hε.1 hend hpull
  exact hflux.symm.trans ((integral_congr_ae (ae_restrict_of_ae hpair.symm)).trans hlocal)

/-- The resulting disk bound uses the original weak load and the
native volume on the actual Bolza surface. -/
theorem disk_bound_of_weak (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (u : H) (f d : Space → ℝ) (hfLp : MemLp f 2 μ) (hd : MemLp d 2 μ)
    (hu : (fun x => val u x) =ᵐ[μ] f)
    (hf : ContDiffOn ℝ 1 (f ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet)
    (hweak : ∀ v : H, Reference.energy G A u v = inner ℝ (hd.toLp d) (val v)) :
    sSup (range (fun p => |f p|)) ≤
      nativeL2 G f / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ∧
    nativeL2 G f / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ≤
      (6 / 10) * nativeL2 G f + (3 / 10) * nativeL2 G d := by
  have hfc : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  exact NativeAnnularTransfer.disk_transfer_of_annular_tests G hG hfc hfLp hd
    (annularIdentity G A hG u f d hd hu hf hweak)

end Bolza.KYBall.NativeWeakRadial

#print axioms Bolza.KYBall.NativeWeakRadial.annularIdentity
#print axioms Bolza.KYBall.NativeWeakRadial.disk_bound_of_weak

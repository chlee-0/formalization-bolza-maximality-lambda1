/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPDiskVolume
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
import TauCeti.Analysis.Complex.Conformal.Laplacian

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierDisk

open Complex Filter InnerProductSpace Laplacian Metric Set Topology
open scoped UpperHalfPlane ComplexConjugate ContDiff
open ThinPartCayleySchwarz

/-- The coordinate representative is the one used to define TauCeti's strong Laplacian. -/
def upperCoordinates (f : ℍ → ℂ) : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex

def diskFunction (z : ℍ) (f : ℍ → ℂ) : ℂ → ℂ := f ∘ WPDiskVolume.cayleyDiffeomorph z

theorem diskFunction_zero (z : ℍ) (f : ℍ → ℂ) : diskFunction z f 0 = f z :=
  congrArg f (fromDisk_zero z)

theorem continuous_of_coordinates {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous f := by
  have h := hf.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun w => w.im_pos)
  have he : upperCoordinates f ∘ UpperHalfPlane.coe = f := by
    funext w
    change f (UpperHalfPlane.ofComplex (w : ℂ)) = f w
    rw [UpperHalfPlane.ofComplex_apply]
  exact he ▸ h

theorem fromDisk_dist (z : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    dist z (fromDisk z u) = 2 * Real.artanh ‖u‖ := by
  have h := toDisk_norm z (fromDisk z u)
  rw [WPDiskEmbedding.toDisk_fromDisk z u hu] at h
  rw [h, Real.artanh_tanh, dist_comm]
  ring

theorem diskFunction_germ (z : ℍ) (f : ℍ → ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    diskFunction z f =ᶠ[𝓝 u] upperCoordinates f ∘ inverseExpr z := by
  filter_upwards [WPDiskVolume.fromDisk_coe_germ z u hu] with v hv
  change f (fromDisk z v) = f (UpperHalfPlane.ofComplex (inverseExpr z v))
  rw [← hv, UpperHalfPlane.ofComplex_apply]

theorem diskFunction_contDiffOn (z : ℍ) {f : ℍ → ℂ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ n (diskFunction z f) (ball 0 1) := by
  intro u hu
  have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hpos : inverseExpr z u ∈ UpperHalfPlane.upperHalfPlaneSet := inverseExpr_pos z u hu'
  have h := (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hpos)).comp u
    (((inverseExpr_analyticAt z u hu').of_le (by simp)).restrict_scalars ℝ)
  exact (h.congr_of_eventuallyEq (diskFunction_germ z f hu')).contDiffWithinAt

/-- The nonnegative Laplacian for the disk density `4 / (1 - ‖u‖²)²`. -/
def diskLaplacian (F : ℂ → ℂ) (u : ℂ) : ℂ :=
  -(WPDiskMeanValue.density u)⁻¹ • Δ F u

theorem diskLaplacian_pullback (z : ℍ) {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet)
    {u : ℂ} (hu : ‖u‖ < 1) :
    diskLaplacian (diskFunction z f) u =
      TauCeti.UpperHalfPlane.hyperbolicLaplacian f (fromDisk z u) := by
  have hm : ContDiffAt ℂ 2 (inverseExpr z) u :=
    (inverseExpr_analyticAt z u hu).of_le (by simp)
  have hpos : inverseExpr z u ∈ UpperHalfPlane.upperHalfPlaneSet := inverseExpr_pos z u hu
  have hδ := TauCeti.laplacian_comp_eq_norm_deriv_sq_smul
    (hf.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hpos)) hm
  have hD := WPDiskVolume.cayley_density z u hu
  have hscalar : -(WPDiskMeanValue.density u)⁻¹ *
      Complex.normSq (((z : ℂ) - conj (z : ℂ)) / (1 - u) ^ 2) =
        -(fromDisk z u).im ^ 2 := by
    rw [← hD, neg_mul, inv_div, div_mul_cancel₀ _
      (Complex.normSq_pos.mpr (WPDiskVolume.inverseExpr_deriv_ne z u hu)).ne']
  rw [diskLaplacian, (laplacian_congr_nhds (diskFunction_germ z f hu)).self_of_nhds, hδ,
    (WPDiskVolume.inverseExpr_hasDerivAt z u hu).deriv, ← Complex.normSq_eq_norm_sq,
    smul_smul, hscalar, TauCeti.UpperHalfPlane.hyperbolicLaplacian_apply,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, fromDisk_coe z u hu,
    upperCoordinates]

end Bolza.SpectralTrace.EigenfunctionMultiplierDisk

#print axioms Bolza.SpectralTrace.EigenfunctionMultiplierDisk.diskFunction_contDiffOn

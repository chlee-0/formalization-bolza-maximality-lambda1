/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CayleyAnnularFlux
import Bolza.KYBall.NativeDiskWeak
import Bolza.KYBall.NativeUpperPairGlobal
import Bolza.KYBall.NativeUpperSmooth

/-! Transport a supported native weak test to a flat conformal disk. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeCayleyWeak

open GluedCurve MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartCayleySchwarz (fromDisk inverseExpr)
open RadialCoordinates (diskRadius)
open EuclideanRadialPair (pairing)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "lift" => Reference.lift G A
local notation "upper" => UpperHalfPlane.upperHalfPlaneSet

/-- Localize the native energy on the same measure and carry both test
integrals to the Cayley disk, where the load absorbs the area weight. -/
theorem energy_eq_iff_flat (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) {r : ℝ} (hr : r ≤ 1)
    (u : H) (f d t : Space → ℝ) (hd : MemLp d 2 μ)
    (hu : (val u : Space → ℝ) =ᵐ[μ] f)
    (hf : ContDiffOn ℝ 1 (f ∘ G.projection ∘ UpperHalfPlane.ofComplex) upper)
    (ht : Reference.Smooth t) (hs : tsupport t ⊆ G.projection '' ball z r) :
    let U := ball (0 : ℂ) (diskRadius r)
    let F := f ∘ G.projection ∘ UpperHalfPlane.ofComplex ∘ inverseExpr z
    let T := t ∘ G.projection ∘ UpperHalfPlane.ofComplex ∘ inverseExpr z
    let L := fun w => WPDiskMeanValue.density w * d (G.projection (fromDisk z w))
    IntegrableOn (fun w => L w * T w) U ∧
      ((Reference.energy G A u (lift t ht) = inner ℝ (hd.toLp d) (val (lift t ht))) ↔
        (∫ w in U, pairing F T w) = ∫ w in U, L w * T w) := by
  intro U F T L
  have hv := T3AxialBaseline.liftSmooth_ae G A t ht
  have htLp : MemLp t 2 μ := (memLp_congr_ae hv).mp (Lp.memLp (val (lift t ht)))
  have hprod : IntegrableOn (fun w => d (G.projection w) * t (G.projection w)) (ball z r) :=
    (DiskEmbedding.disk_memLp G hG z hr hd).integrable_mul
      (DiskEmbedding.disk_memLp G hG z hr htLp)
  have hT := (NativeUpperSmooth.contDiffOn G ht).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hpair := NativeUpperPairGlobal.pairing_ae G A u (lift t ht) f t hu hv hf hT
  have hF : (∫ w in ball z r, Gap.GroundStateWeak.pairing G A u (lift t ht) (G.projection w)) =
      ∫ w in U, pairing F T w :=
    (integral_congr_ae (ae_restrict_of_ae hpair)).trans
      (CayleyAnnularFlux.integral_eq_disk_pairing z r hf hT)
  have hread (w : ℂ) (hw : w ∈ U) : T w = t (G.projection (fromDisk z w)) := by
    have hunit : ‖w‖ < 1 := (mem_ball_zero_iff.mp hw).trans (Real.tanh_lt_one (r / 2))
    change t (G.projection (UpperHalfPlane.ofComplex (inverseExpr z w))) = _
    rw [← ThinPartCayleySchwarz.fromDisk_ofComplex z w hunit]
  have hmul (w : ℂ) (hw : w ∈ U) :
      WPDiskMeanValue.density w • (d (G.projection (fromDisk z w)) *
        t (G.projection (fromDisk z w))) = L w * T w := by
    simp only [L, hread w hw, smul_eq_mul, mul_assoc]
  have hload := HyperbolicPolarIntegral.integral_cayley z r hprod
  rw [setIntegral_congr_fun measurableSet_ball hmul] at hload
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, ← CayleyRestriction.fromDisk_ball_map z r] at hprod
    have hi := hprod.comp_aemeasurable (CayleyRestriction.fromDisk_ball_aemeasurable z r)
    unfold WPDiskVolume.diskMeasure at hi
    have h := (integrable_withDensity_iff_integrable_smul' WPDiskVolume.density_measurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hi
    apply h.congr
    have hU : MeasurableSet U := measurableSet_ball
    have hmem : ∀ᵐ w ∂(volume : Measure ℂ).restrict U, w ∈ U := ae_restrict_mem hU
    exact hmem.mono fun w hw => by
      have hnonneg : 0 ≤ WPDiskMeanValue.density w := div_nonneg (by norm_num) (sq_nonneg _)
      simpa only [Function.comp_apply, ENNReal.toReal_ofReal hnonneg] using hmul w hw
  · rw [← hF, ← hload]
    exact NativeDiskWeak.energy_eq_iff_disk G A hG z hr u d hd t ht hs

end Bolza.KYBall.NativeCayleyWeak

#print axioms Bolza.KYBall.NativeCayleyWeak.energy_eq_iff_flat

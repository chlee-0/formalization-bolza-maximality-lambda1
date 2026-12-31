/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CayleyRadialTest
import Bolza.KYBall.NativeDiskTest
import Bolza.KYBall.NativeDiskWeak

/-! Insert the literal annular cutoff into the native weak equation. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeAnnularTest

open GluedCurve MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartCayleySchwarz (toDisk fromDisk_toDisk)
open RadialCoordinates (diskRadius)
open WeakRadialCutoff (cutoff)
open CayleyRadialTest (squareProfile diskProfile_contDiffOn diskProfile_eq_zero squareProfile_fromDisk)

theorem exists_cutoff (G : Geometry) (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hend : r + ε < 1) :
    ∃ t : Space → ℝ, Reference.Smooth t ∧
      tsupport t ⊆ G.projection '' ball z 1 ∧
      ∀ w ∈ ball z 1, t (G.projection w) = cutoff r ε (dist w z) := by
  have hR := (WPDiskEmbedding.tanh_lt_tanh_iff ((r + ε) / 2) (1 / 2)).mpr
    (by linarith : (r + ε) / 2 < 1 / 2)
  obtain ⟨t, ht, hs, he⟩ :=
    NativeDiskTest.exists_test G hG z (R := diskRadius (r + ε)) hR
      (squareProfile r ε ∘ Complex.normSq)
      ((diskProfile_contDiffOn hr hε).mono fun u hu =>
        mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans (Real.tanh_lt_one _)))
      (fun u hu hn => diskProfile_eq_zero z hε
        ((mem_ball_zero_iff.mp hu).trans (Real.tanh_lt_one _)) hn)
  refine ⟨t, ht, hs, ?_⟩
  intro w hw
  rw [he w hw]
  change squareProfile r ε (Complex.normSq (toDisk z w)) = _
  rw [squareProfile_fromDisk z
      (((WPDiskEmbedding.toDisk_ball_iff z w 1).mpr hw).trans (Real.tanh_lt_one _)),
    fromDisk_toDisk]

theorem weak_annular_test (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hG : DiskEmbedding.injRadiusAtLeastOne G) (z : ℍ) (u : Reference.H1 G A)
    (d : Space → ℝ) (hd : MemLp d 2 (BolzaSpectralInput.nativeVolume G))
    (hweak : ∀ v : Reference.H1 G A,
      Reference.energy G A u v = inner ℝ (hd.toLp d) (Reference.value G A v))
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hend : r + ε < 1) :
    ∃ (t : Space → ℝ) (ht : Reference.Smooth t),
      tsupport t ⊆ G.projection '' ball z 1 ∧
      (∀ w ∈ ball z 1, t (G.projection w) = cutoff r ε (dist w z)) ∧
      (∫ w in ball z 1, Gap.GroundStateWeak.pairing G A u
        (Reference.lift G A t ht) (G.projection w)) =
        ∫ w in ball z 1, d (G.projection w) * cutoff r ε (dist w z) := by
  obtain ⟨t, ht, hs, hpull⟩ := exists_cutoff G hG z hr hε hend
  refine ⟨t, ht, hs, hpull, (NativeDiskWeak.weak_on_disk G A hG z u d hd hweak t ht hs).trans ?_⟩
  exact setIntegral_congr_fun measurableSet_ball fun w hw =>
    congrArg (fun y => d (G.projection w) * y) (hpull w hw)

end Bolza.KYBall.NativeAnnularTest

#print axioms Bolza.KYBall.NativeAnnularTest.exists_cutoff
#print axioms Bolza.KYBall.NativeAnnularTest.weak_annular_test
